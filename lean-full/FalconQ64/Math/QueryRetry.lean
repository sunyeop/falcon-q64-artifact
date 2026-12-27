/-
The one-query test sees only the hash prefix. The signing experiment keeps
the original hash and salt. QueryTV and QueryUniformHash supply the per-target
comparison and the uniform-target rejection bound.
-/
import FalconQ64.Math.DirectRetry
import FalconQ64.Math.EventTransfer
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false
set_option exponentiation.threshold 2000

namespace FalconQ64.Math.QueryRetry

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (saltAtt saltLen AttemptCtx)
open FalconQ64.Spec.SignAttempt (SignTarget)
open FalconQ64.Spec.Output (CandidateOutcome)
open scoped ENNReal

/-- Compare retry probabilities at a fixed request. The test returns one
with probabilities f and u on salted and uniform inputs. At a uniform
target, i and q are the ideal and fixed-point probabilities of no signature.
The uniform prefix has insufficient words with probability s. -/
structure RetryComparison (n : ℕ) (pI pQ : ℝ) : Prop where
  ideal_le_fixed : pI ≤ pQ + 1 / 2 ^ 33
  test_bounds : ∃ f u i q s : ℝ,
    pQ ≤ f ∧ |f - u| ≤ 1 / 2 ^ 16 ∧ u ≤ q + s ∧ s ≤ 1 / 2 ^ (2*n) ∧
    q ≤ i + 1 / 2 ^ 33 ∧ i ≤ 2173 / 1000000

/-- Both conditional retry probabilities are below the common bound, even for a
request chosen from the preceding replies. -/
theorem retry_le {n : ℕ} {pI pQ : ℝ} (hn : 512 ≤ n) (h : RetryComparison n pI pQ) :
    pI ≤ 11/5000 ∧ pQ ≤ 11/5000 := by
  obtain ⟨f,u,i,q,s, hq, ha, hu, hs, hqi, hi⟩ := h.test_bounds
  have hss : s ≤ 1 / (2:ℝ)^33 :=
    hs.trans (one_div_le_one_div_of_le (by norm_num)
      (pow_le_pow_right₀ (by norm_num) (by omega)))
  have hd := (abs_le.mp ha).2
  constructor <;> linarith [h.ideal_le_fixed]

/-! ### Applying the comparison to the actual salted-attempt kernels -/

/-- The test outputs 1 on a rejected point or an arithmetic failure. A decoder
shortage also outputs 1 via the `none` case of `saltKernel`. -/
def noSignature : Set CandidateOutcome := {.retry, .arithmeticFailure}

/-- Probability that the finite test outputs 1 on the challenge distribution. The
decoder takes the challenge bytes only and cannot read the challenge key (salt). -/
noncomputable def testProb (Q : SignTarget → PMF CandidateOutcome)
    (decode : List ℕ → Option SignTarget) (challenge : PMF (List ℕ)) : ℝ :=
  prob (challenge.bind (DirectRetry.saltKernel Q decode)) noSignature

private theorem finite_event {α : Type} (μ : PMF α) (A : Set α) :
    μ.toOuterMeasure A ≠ ∞ := by
  apply ne_top_of_le_ne_top ENNReal.one_ne_top
  rw [PMF.toOuterMeasure_apply]
  exact (tsum_le_tsum fun x =>
    Set.indicator_le_self' (fun _ _ => zero_le) x).trans (PMF.tsum_coe _).le

private theorem bind_event_mono {α β : Type} (μ : PMF α) (κ κ' : α → PMF β)
    (A : Set β) (h : ∀ x ∈ μ.support, prob (κ x) A ≤ prob (κ' x) A) :
    prob (μ.bind κ) A ≤ prob (μ.bind κ') A := by
  apply ENNReal.toReal_mono (finite_event _ _)
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  apply tsum_le_tsum
  intro x
  by_cases hx : x ∈ μ.support
  · exact mul_le_mul_right ((ENNReal.toReal_le_toReal (finite_event _ _) (finite_event _ _)).mp
      (h x hx)) _
  · simp [(PMF.apply_eq_zero_iff _ _).2 hx]

theorem event_tv {α : Type} (μ ν : PMF α) (A : Set α)
    (h : tvPMF μ ν ≤ 1 / 2^33) : prob μ A ≤ prob ν A + 1 / 2^33 := by
  rw [prob_eq_massOn, prob_eq_massOn]
  exact (massOn_le_add_tvDist _ _ (dens_isProb μ) (dens_isProb ν) A).trans
    (add_le_add_right h _)

private theorem tv_symm {α : Type} (μ ν : PMF α) : tvPMF μ ν = tvPMF ν μ := by
  unfold tvPMF tvDist
  congr 1
  exact tsum_congr (fun x => abs_sub_comm _ _)

/-- Whenever the prefix suffices, the full and bounded decoders give the same
probability of returning no signature. The test may therefore use a dummy salt. -/
def PrefixAgreement (Q : SignTarget → PMF CandidateOutcome) (ctx : AttemptCtx)
    (F : List ℕ → List ℕ) (decode : List ℕ → Option SignTarget) : Prop :=
  ∀ r ∈ (streamDist saltLen).support, ∀ st', decode (F r) = some st' →
    ∃ st, ctx r = some st ∧ prob (Q st) noSignature = prob (Q st') noSignature

theorem test_dominates_noSignature (Q : SignTarget → PMF CandidateOutcome) (ctx : AttemptCtx)
    (F : List ℕ → List ℕ) (decode : List ℕ → Option SignTarget)
    (hmatch : PrefixAgreement Q ctx F decode) :
    prob (saltAtt Q ctx) noSignature ≤ testProb Q decode ((streamDist saltLen).map F) := by
  rw [DirectRetry.saltAtt_eq, testProb, PMF.bind_map]
  apply bind_event_mono
  intro r hr
  simp only [Function.comp_apply]
  cases h : decode (F r) with
  | none =>
    apply (prob_le_one _ _).trans
    simp only [DirectRetry.saltKernel, h, prob, PMF.toOuterMeasure_apply]
    rw [tsum_eq_single CandidateOutcome.retry]
    · simp [Set.indicator, noSignature]
    · intro o ho
      simp [Set.indicator, PMF.pure_apply, ho]
  | some st' =>
    obtain ⟨st,hctx,he⟩ := hmatch r hr st' h
    simpa only [DirectRetry.saltKernel, h, hctx] using he.le

theorem retry_le_noSignature (μ : PMF CandidateOutcome) :
    prob μ {.retry} ≤ prob μ noSignature := by
  apply ENNReal.toReal_mono (finite_event _ _)
  apply MeasureTheory.OuterMeasure.mono
  exact Set.singleton_subset_iff.mpr (by simp [noSignature])

theorem test_dominates (Q : SignTarget → PMF CandidateOutcome) (ctx : AttemptCtx)
    (F : List ℕ → List ℕ) (decode : List ℕ → Option SignTarget)
    (hmatch : PrefixAgreement Q ctx F decode) :
    prob (saltAtt Q ctx) {.retry} ≤ testProb Q decode ((streamDist saltLen).map F) :=
  (retry_le_noSignature _).trans (test_dominates_noSignature Q ctx F decode hmatch)

/-- Fewer than n accepted words in 2n independent uniform 16-bit words. -/
noncomputable def shortage (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n,
    ((2*n).choose i : ℝ) * (61445/65536)^i * (4091/65536)^(2*n-i)

/-- Bounding each word-rejection factor by 1/16 and summing the binomial
coefficients over all subsets gives the decoder error charged to the test. -/
theorem shortage_le (n : ℕ) : 0 ≤ shortage n ∧ shortage n ≤ 1 / 2^(2*n) := by
  unfold shortage
  constructor
  · apply Finset.sum_nonneg
    intro i _
    positivity
  have hsum : (∑ i ∈ Finset.range (2*n+1), ((2*n).choose i : ℝ)) = 2^(2*n) := by
    simpa only [one_pow, one_mul, show (1:ℝ)+1=2 by norm_num]
      using (add_pow (1:ℝ) 1 (2*n)).symm
  calc
    _ ≤ ∑ i ∈ Finset.range n, ((2*n).choose i : ℝ) * (1/16)^n := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (show n ≤ 2*n-i by omega)).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
    _ ≤ ∑ i ∈ Finset.range (2*n+1), ((2*n).choose i : ℝ) * (1/16)^n :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
    _ = _ := by
      rw [← Finset.sum_mul, hsum, pow_mul, ← mul_pow, show (2:ℝ)^2 * (1/16) = 1/(2^2) by norm_num,
          div_pow, one_pow]

/-- The uniform-input decoder premise identifies its conditional target distribution
and bounds the probability of a shortage. The PRF premise concerns a single challenge
for the fixed message; no secret salt is passed to the test. -/
theorem of_challenges {n : ℕ} (I Q : SignTarget → PMF CandidateOutcome)
    (ctx : AttemptCtx) (F : List ℕ → List ℕ) (decode : List ℕ → Option SignTarget)
    (uniformTargets : PMF SignTarget)
    (htv : ∀ st, tvPMF (Q st) (I st) ≤ 1 / 2^33)
    (hideal : prob (uniformTargets.bind I) noSignature ≤ 2173 / 1000000)
    (hdecode : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 / 2 ^ (2*n) ∧
      testProb Q decode (streamDist (4*n)) =
        s + (1 - s) * prob (uniformTargets.bind Q) noSignature)
    (hmatch : PrefixAgreement Q ctx F decode)
    (hprf : |testProb Q decode ((streamDist saltLen).map F) -
      testProb Q decode (streamDist (4*n))| ≤ 1 / 2^16) :
    RetryComparison n (prob (saltAtt I ctx) {.retry}) (prob (saltAtt Q ctx) {.retry}) := by
  obtain ⟨s,hs,hs',hu⟩ := hdecode
  constructor
  · apply event_tv
    rw [tv_symm]
    exact DirectRetry.saltAtt_tv_le Q I (by norm_num) htv ctx
  · refine ⟨_, _, _, prob (uniformTargets.bind Q) noSignature, s,
      test_dominates Q ctx F decode hmatch, hprf, ?_, hs', ?_, hideal⟩
    · rw [hu]
      nlinarith [prob_nonneg (uniformTargets.bind Q) noSignature]
    · apply event_tv
      exact DirectRetry.tvPMF_bind_le uniformTargets Q I (by norm_num) (fun st _ => htv st)

/-! ### Distribution of the truncated hash decoder on uniform bytes -/

namespace Decoder
open FalconQ64.Spec.SignLoop

theorem byteDist_tsum (f : ℕ → ℝ≥0∞) :
    ∑' a, byteDist a * f a = (∑ a ∈ Finset.range 256, f a) * (256 : ℝ≥0∞)⁻¹ := by
  rw [tsum_eq_sum (s := Finset.range 256), Finset.sum_mul]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [byteDist_apply, ite_eq_left (Finset.mem_range.1 ha), mul_comm]
  · intro a ha
    rw [byteDist_apply, ite_eq_right (by simpa using ha), zero_mul]

/-! ### Tapes as streams -/

/-- A finite byte tape read as a byte stream. Bytes past the end read as `0`; `hashToPoint n K`
never reads them on a tape of length `2 K` (`hashToPoint_prefix`). -/
def tapeStream (tape : List ℕ) : ℕ → ℕ := fun i => tape.getD i 0

theorem prefixBytes_tapeStream (tape : List ℕ) :
    prefixBytes (tapeStream tape) tape.length = tape := by
  apply List.ext_getElem
  · simp [prefixBytes]
  · intro i h1 h2
    simp [prefixBytes, tapeStream, List.getElem?_eq_getElem h2]

/-- `hashToPoint` with a budget of `K` words reads only the first `2 K` bytes of the stream. -/
theorem hashToPoint_prefix (n K : ℕ) (f : ℕ → ℕ) :
    hashToPoint n K f = hashToPoint n K (tapeStream (prefixBytes f (2 * K))) := by
  have e := prefixBytes_tapeStream (prefixBytes f (2 * K))
  rw [prefixBytes_length] at e
  simp only [hashToPoint, e]

/-! ### The law of `hashToPoint` on uniform bytes -/

/-- The law of `hashToPoint n K` on `2 K` i.i.d. uniform bytes. -/
noncomputable def hashLaw (n K : ℕ) : PMF (Option (List ℕ)) :=
  (streamDist (2 * K)).map fun tape => hashToPoint n K (tapeStream tape)

/-- Number of word sequences of length `K` (out of `65536^K`) with at least `n` accepted words:
`Σ_{j=n}^{K} C(K, j) 61445^j 4091^(K-j)`. -/
def hashCount (n K : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc n K, K.choose j * 61445 ^ j * 4091 ^ (K - j)

/-- `hashSucc n K = P(at least n of K i.i.d. uniform 16-bit words are < 5q)`. -/
noncomputable def hashSucc (n K : ℕ) : ℝ≥0∞ := (hashCount n K : ℝ≥0∞) / 65536 ^ K

/-! ### The count `hashCount` -/

theorem hashCount_eq_range (n K : ℕ) :
    hashCount n K = ∑ j ∈ Finset.range (K + 1),
      if n ≤ j then K.choose j * 61445 ^ j * 4091 ^ (K - j) else 0 := by
  unfold hashCount
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
  omega

theorem hashCount_zero (K : ℕ) : hashCount 0 K = 65536 ^ K := by
  rw [hashCount_eq_range, show (65536 : ℕ) = 61445 + 4091 from rfl, add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ite_eq_left (Nat.zero_le j), Nat.cast_id]
  ring

theorem hashCount_succ_zero (m : ℕ) : hashCount (m + 1) 0 = 0 := by
  simp [hashCount]

theorem hashCount_anti (n n' K : ℕ) (h : n ≤ n') : hashCount n' K ≤ hashCount n K := by
  unfold hashCount
  exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc h le_rfl)

/-- Count successful tapes by whether the first word is discarded (4091 values)
or retained (61445 values). -/
theorem hashCount_succ (n K : ℕ) :
    hashCount (n + 1) (K + 1) = 4091 * hashCount (n + 1) K + 61445 * hashCount n K := by
  rw [hashCount_eq_range (n + 1) (K + 1), hashCount_eq_range (n + 1) K, hashCount_eq_range n K,
    Finset.sum_range_succ']
  rw [ite_eq_right (by omega), add_zero]
  have e1 : ∀ i ∈ Finset.range (K + 1),
      (if n + 1 ≤ i + 1 then (K + 1).choose (i + 1) * 61445 ^ (i + 1) * 4091 ^ (K + 1 - (i + 1))
        else 0) =
      61445 * (if n ≤ i then K.choose i * 61445 ^ i * 4091 ^ (K - i) else 0) +
        (if n + 1 ≤ i + 1 then K.choose (i + 1) * 61445 ^ (i + 1) * 4091 ^ (K - i) else 0) := by
    intro i _
    by_cases h : n ≤ i
    · rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_left (by omega), Nat.choose_succ_succ',
        show K + 1 - (i + 1) = K - i by omega]
      ring
    · rw [ite_eq_right (by omega), ite_eq_right h, ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have e2 : ∑ i ∈ Finset.range (K + 1),
      (if n + 1 ≤ i + 1 then K.choose (i + 1) * 61445 ^ (i + 1) * 4091 ^ (K - i) else 0) =
      4091 * ∑ j ∈ Finset.range (K + 1),
        (if n + 1 ≤ j then K.choose j * 61445 ^ j * 4091 ^ (K - j) else 0) := by
    rw [Finset.sum_range_succ, Finset.mul_sum, Finset.sum_range_succ' _ K]
    simp only [Nat.choose_succ_self, zero_mul, ite_self, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    by_cases h : n ≤ i
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), show K - i = K - (i + 1) + 1 by omega, pow_succ]
      ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
  rw [e2]
  ring

/-! ### The law on tapes -/

/-- The first `n` coefficients, or `none`. -/
def firstN (n : ℕ) (cs : List ℕ) : Option (List ℕ) :=
  if n ≤ cs.length then some (cs.take n) else none

theorem firstN_zero (cs : List ℕ) : firstN 0 cs = some [] := by simp [firstN]

theorem firstN_succ_cons (m r : ℕ) (cs : List ℕ) :
    firstN (m + 1) (r :: cs) = (firstN m cs).map (r :: ·) := by
  unfold firstN
  by_cases h : m ≤ cs.length
  · rw [ite_eq_left (by simp; omega), ite_eq_left h]
    simp
  · rw [ite_eq_right (by simp; omega), ite_eq_right h]
    rfl

theorem hashCoeffs_nil : hashCoeffs [] = [] := rfl

theorem hashCoeffs_word (w : ℕ) (rest : List ℕ) :
    hashCoeffs (w % 256 :: w / 256 :: rest) =
      if w < hashBound then (w % 12289) :: hashCoeffs rest else hashCoeffs rest := by
  have hw : w % 256 + 256 * (w / 256) = w := Nat.mod_add_div w 256
  by_cases h : w < hashBound <;> simp [hashCoeffs, leWords, hw, h]

theorem hashToPoint_tape (n K : ℕ) (tape : List ℕ) (h : tape.length = 2 * K) :
    hashToPoint n K (tapeStream tape) = firstN n (hashCoeffs tape) := by
  have e := prefixBytes_tapeStream tape
  rw [h] at e
  simp only [hashToPoint, firstN, e]

theorem streamDist_len {L : ℕ} {tape : List ℕ} (h : tape ∈ (streamDist L).support) :
    tape.length = L := by
  rw [PMF.mem_support_iff, streamDist_apply] at h
  by_contra hc
  exact h (ite_eq_right fun h' => hc h'.1)

theorem hashLaw_eq (n K : ℕ) :
    hashLaw n K = (streamDist (2 * K)).map fun tape => firstN n (hashCoeffs tape) := by
  unfold hashLaw
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  refine bind_congr_support _ _ _ fun tape ht => ?_
  simp only [Function.comp_apply, hashToPoint_tape n K tape (streamDist_len ht)]

theorem sum_bytes_words (g : ℕ → ℕ → ℝ≥0∞) :
    ∑ b0 ∈ Finset.range 256, ∑ b1 ∈ Finset.range 256, g b0 b1 =
      ∑ w ∈ Finset.range 65536, g (w % 256) (w / 256) := by
  rw [Finset.sum_comm]
  have key : ∀ m, ∑ b1 ∈ Finset.range m, ∑ b0 ∈ Finset.range 256, g b0 b1 =
      ∑ w ∈ Finset.range (256 * m), g (w % 256) (w / 256) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, show 256 * (m + 1) = 256 * m + 256 by ring,
        Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_range.1 hx
      rw [show (256 * m + x) % 256 = x by omega, show (256 * m + x) / 256 = m by omega]
  exact key 256

/-- One word of the tape: the law after `K + 1` words is the average over the `65536` values of the
first word. -/
theorem word_step {α : Type} (K : ℕ) (F : List ℕ → α) (x : α) :
    ((streamDist (2 * (K + 1))).map F) x =
      (∑ w ∈ Finset.range 65536,
        ((streamDist (2 * K)).map fun rest => F (w % 256 :: w / 256 :: rest)) x) *
        (65536 : ℝ≥0∞)⁻¹ := by
  rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, streamDist_succ, streamDist_succ]
  simp only [PMF.map_bind, PMF.map_comp, PMF.bind_apply, byteDist_tsum, ← Finset.sum_mul, mul_assoc]
  rw [sum_bytes_words (fun b0 b1 => ((streamDist (2 * K)).map (F ∘ (b0 :: ·) ∘ (b1 :: ·))) x),
    show (256 : ℝ≥0∞)⁻¹ * 256⁻¹ = 65536⁻¹ by
      rw [← ENNReal.mul_inv (by norm_num) (by norm_num)]; norm_num]
  rfl

theorem map_cons_some {α : Type} (μ : PMF α) (g : α → Option (List ℕ)) (a b : ℕ) (l : List ℕ) :
    (μ.map fun x => (g x).map (a :: ·)) (some (b :: l)) = if a = b then (μ.map g) (some l) else 0 := by
  rw [PMF.map_apply, PMF.map_apply]
  split_ifs with hab
  · subst hab
    refine tsum_congr fun x => ?_
    rcases g x with _ | l' <;> simp
  · refine tsum_eq_zero_iff.2 fun x => ?_
    rcases g x with _ | l' <;> simp [Ne.symm hab]

theorem sum_range_mod (f : ℕ → ℝ≥0∞) (a : ℕ) :
    ∑ w ∈ Finset.range (12289 * a), f (w % 12289) = a * ∑ r ∈ Finset.range 12289, f r := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show 12289 * (a + 1) = 12289 * a + 12289 by ring, Finset.sum_range_add, ih]
    have : ∑ x ∈ Finset.range 12289, f ((12289 * a + x) % 12289) =
        ∑ r ∈ Finset.range 12289, f r :=
      Finset.sum_congr rfl fun x hx => by
        have := Finset.mem_range.1 hx
        rw [show (12289 * a + x) % 12289 = x by omega]
    rw [this]
    push_cast
    ring

/-- A bit for every retained position, including positions after the
first `n` retained words. -/
def retained (tape : List ℕ) : List Bool :=
  (leWords tape).map fun w => decide (w < hashBound)

theorem retained_word (w : ℕ) (rest : List ℕ) :
    retained (w % 256 :: w / 256 :: rest) =
      decide (w < hashBound) :: retained rest := by
  simp only [retained, leWords, Nat.mod_add_div, List.map_cons]

/-- Joint mass of a condition on all positions and sufficient retained words. -/
noncomputable def retainedMass (K n : ℕ) (P : List Bool → Bool) : ℝ≥0∞ :=
  ((streamDist (2 * K)).map fun tape =>
    P (retained tape) && decide (n ≤ (retained tape).count true)) true

/-- Joint mass of the position condition and the particular residue prefix `c`. -/
noncomputable def jointMass (K : ℕ) (c : List ℕ) (P : List Bool → Bool) : ℝ≥0∞ :=
  ((streamDist (2 * K)).map fun tape =>
    if P (retained tape) then firstN c.length (hashCoeffs tape) else none) (some c)

private theorem retainedMass_succ (K n : ℕ) (P : List Bool → Bool) :
    retainedMass (K + 1) (n + 1) P =
      (4091 * retainedMass K (n + 1) (fun bs => P (false :: bs)) +
        61445 * retainedMass K n (fun bs => P (true :: bs))) * (65536 : ℝ≥0∞)⁻¹ := by
  unfold retainedMass
  rw [word_step]
  refine congrArg (· * (65536 : ℝ≥0∞)⁻¹) ?_
  let no := retainedMass K (n + 1) (fun bs => P (false :: bs))
  let yes := retainedMass K n (fun bs => P (true :: bs))
  have h : ∀ w, ((streamDist (2 * K)).map fun rest =>
      let bs := retained (w % 256 :: w / 256 :: rest)
      P bs && decide (n + 1 ≤ bs.count true)) true =
      if w < hashBound then yes else no := by
    intro w
    by_cases hw : w < hashBound <;>
      simp [yes, no, retainedMass, retained_word, hw]
  simp only [h]
  rw [show (65536 : ℕ) = 61445 + 4091 from rfl, Finset.sum_range_add]
  have hb : ∑ w ∈ Finset.range 61445, (if w < hashBound then yes else no) = 61445 * yes := by
    rw [Finset.sum_congr rfl fun w hw => ite_eq_left (by
      have := Finset.mem_range.1 hw; unfold hashBound; omega)]
    simp
  have ha : ∑ w ∈ Finset.range 4091, (if 61445 + w < hashBound then yes else no) = 4091 * no := by
    rw [Finset.sum_congr rfl fun w _ => ite_eq_right (by unfold hashBound; omega)]
    simp
  rw [hb, ha, add_comm]
  rfl

private theorem jointMass_nil (K : ℕ) (P : List Bool → Bool) :
    jointMass K [] P = retainedMass K 0 P := by
  unfold jointMass retainedMass
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun t => ?_
  cases P (retained t) <;> simp [firstN_zero]

private theorem firstN_allowed (g : Bool) (n r : ℕ) (cs : List ℕ) :
    (if g then firstN (n + 1) (r :: cs) else none) =
      (if g then firstN n cs else none).map (r :: ·) := by
  rw [firstN_succ_cons]
  cases g <;> rfl

private theorem jointMass_succ_cons (P : List Bool → Bool) (K c0 : ℕ) (c' : List ℕ) (hc0 : c0 < 12289) :
    jointMass (K + 1) (c0 :: c') P =
      (4091 * jointMass K (c0 :: c') (fun bs => P (false :: bs)) +
       5 * jointMass K c' (fun bs => P (true :: bs))) * (65536 : ℝ≥0∞)⁻¹ := by
  unfold jointMass
  rw [word_step]
  refine congrArg (· * (65536 : ℝ≥0∞)⁻¹) ?_
  let no := jointMass K (c0 :: c') (fun bs => P (false :: bs))
  let yes := jointMass K c' (fun bs => P (true :: bs))
  have hT : ∀ w, ((streamDist (2 * K)).map fun rest =>
      if P (retained (w % 256 :: w / 256 :: rest)) then
        firstN (c0 :: c').length (hashCoeffs (w % 256 :: w / 256 :: rest)) else none) (some (c0 :: c')) =
      if w < hashBound then (if w % 12289 = c0 then yes else 0) else no := by
    intro w
    by_cases h1 : w < hashBound
    · simp only [hashCoeffs_word, retained_word, h1, ite_true, decide_true, List.length_cons,
        firstN_allowed]
      rw [map_cons_some]
      rfl
    · simp only [hashCoeffs_word, retained_word, h1, ite_false, decide_false]
      rfl
  simp only [hT]
  rw [show (65536 : ℕ) = 61445 + 4091 from rfl, Finset.sum_range_add]
  have hA : ∑ x ∈ Finset.range 4091,
      (if 61445 + x < hashBound then (if (61445 + x) % 12289 = c0 then yes else 0)
        else no) = 4091 * no := by
    rw [Finset.sum_congr rfl fun x _ => ite_eq_right (by unfold hashBound; omega)]
    simp
  have hB : ∑ w ∈ Finset.range 61445,
      (if w < hashBound then (if w % 12289 = c0 then yes else 0) else no) =
      5 * yes := by
    rw [Finset.sum_congr rfl fun w hw => ite_eq_left (by
      have := Finset.mem_range.1 hw; unfold hashBound; omega)]
    rw [show (61445 : ℕ) = 12289 * 5 from rfl,
      sum_range_mod (fun r => if r = c0 then yes else 0) 5, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_range.2 hc0)]
    norm_num
  rw [hA, hB, add_comm]
  rfl

/-- The prescribed prefix consists of uniform independent residues, even
if the set of retained positions is known. More generally `P` may be any
event determined by these positions. The identity includes null events. -/
theorem retained_uniform (K : ℕ) (c : List ℕ) (P : List Bool → Bool)
    (hc : ∀ x ∈ c, x < 12289) :
    jointMass K c P * 12289 ^ c.length = retainedMass K c.length P := by
  induction K generalizing c P with
  | zero =>
    cases c with
    | nil => simp [jointMass_nil]
    | cons c0 c' =>
      unfold jointMass retainedMass
      rw [show 2 * 0 = 0 from rfl, show streamDist 0 = PMF.pure [] from rfl,
        PMF.pure_map, PMF.pure_map]
      simp [retained, leWords, firstN, hashCoeffs_nil]
  | succ K ih =>
    cases c with
    | nil => simp [jointMass_nil]
    | cons c0 c' =>
      have hc0 : c0 < 12289 := hc c0 (List.mem_cons_self ..)
      have hc' : ∀ x ∈ c', x < 12289 := fun x hx => hc x (List.mem_cons_of_mem _ hx)
      have h1 := ih (c0 :: c') (fun bs => P (false :: bs)) hc
      have h2 := ih c' (fun bs => P (true :: bs)) hc'
      simp only [List.length_cons] at h1 ⊢
      rw [jointMass_succ_cons P K c0 c' hc0, retainedMass_succ, ← h1, ← h2]
      ring

/-- At a fixed pattern with at least `|c|` retained words, all `q^|c|`
vectors have the same share of that pattern's mass. -/
theorem fixed_positions (K : ℕ) (m : List Bool) (c : List ℕ)
    (hlen : c.length ≤ m.count true) (hc : ∀ x ∈ c, x < 12289) :
    jointMass K c (fun b => decide (b = m)) =
      ((streamDist (2 * K)).map retained) m / 12289 ^ c.length := by
  have hm : retainedMass K c.length (fun b => decide (b = m)) =
      ((streamDist (2 * K)).map retained) m := by
    unfold retainedMass
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun t => ?_
    by_cases h : retained t = m
    · simp [h, hlen]
    · simp [h, Ne.symm h]
  apply (ENNReal.eq_div_iff (pow_ne_zero _ (by norm_num)) (ENNReal.pow_ne_top (by norm_num))).2
  rw [mul_comm, retained_uniform K c _ hc, hm]

/-- Normalizing by a positive pattern probability gives product mass
`(1/q)^|c|`. -/
theorem conditional_uniform (K : ℕ) (m : List Bool) (c : List ℕ)
    (hlen : c.length ≤ m.count true) (hc : ∀ x ∈ c, x < 12289)
    (hm : m ∈ ((streamDist (2 * K)).map retained).support) :
    jointMass K c (fun b => decide (b = m)) / ((streamDist (2 * K)).map retained) m =
      (1 / 12289 : ℝ≥0∞) ^ c.length := by
  have hpos := (PMF.mem_support_iff _ _).mp hm
  have ht := ((streamDist (2 * K)).map retained).apply_ne_top m
  rw [fixed_positions K m c hlen hc]
  simp only [div_eq_mul_inv, one_mul, ENNReal.inv_pow]
  rw [mul_right_comm, ENNReal.mul_inv_cancel hpos ht, one_mul]

/-- Count all patterns with enough retained words. -/
theorem retained_count (K n : ℕ) :
    retainedMass K n (fun _ => true) * 65536 ^ K = (hashCount n K : ℝ≥0∞) := by
  have zero (L : ℕ) : retainedMass L 0 (fun _ => true) = 1 := by
    unfold retainedMass
    simp only [Nat.zero_le, decide_true, Bool.and_true]
    rw [show (fun _ : List ℕ => true) = Function.const _ true from rfl, PMF.map_const]
    simp
  induction K generalizing n with
  | zero =>
    cases n with
    | zero => simp [zero, hashCount_zero]
    | succ n =>
      unfold retainedMass
      rw [show 2 * 0 = 0 from rfl, show streamDist 0 = PMF.pure [] from rfl, PMF.pure_map]
      simp [retained, leWords, hashCount_succ_zero]
  | succ K ih =>
    cases n with
    | zero => simp [zero, hashCount_zero]
    | succ n =>
      rw [retainedMass_succ, hashCount_succ]
      push_cast
      rw [← ih (n+1), ← ih n]
      calc _ = (4091 * (retainedMass K (n+1) (fun _ => true) * 65536 ^ K) +
                61445 * (retainedMass K n (fun _ => true) * 65536 ^ K)) *
                ((65536 : ℝ≥0∞)⁻¹ * 65536) := by ring
        _ = _ := by rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

/-- Marginalizing the position condition recovers the exact binomial expression. -/
theorem retained_success (K n : ℕ) :
    retainedMass K n (fun _ => true) = hashSucc n K := by
  unfold hashSucc
  apply (ENNReal.eq_div_iff (pow_ne_zero _ (by norm_num)) (ENNReal.pow_ne_top (by norm_num))).2
  rw [mul_comm, retained_count]

theorem hashSucc_le_one (n K : ℕ) : hashSucc n K ≤ 1 := by
  unfold hashSucc
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  have h := hashCount_anti 0 n K (Nat.zero_le n)
  rw [hashCount_zero] at h
  exact_mod_cast h

theorem hashSucc_ne_top (n K : ℕ) : hashSucc n K ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (hashSucc_le_one n K)

/-- **Exact distribution.** On `streamDist (2 K)`, every target vector `c ∈ [0, q)^n` has probability
exactly `hashSucc n K / q^n`. -/
theorem hashLaw_some (n K : ℕ) (c : List ℕ) (hlen : c.length = n) (hq : ∀ x ∈ c, x < 12289) :
    hashLaw n K (some c) = hashSucc n K / 12289 ^ n := by
  subst hlen
  rw [hashLaw_eq]
  change jointMass K c (fun _ => true) = _
  apply (ENNReal.eq_div_iff (pow_ne_zero _ (by norm_num)) (ENNReal.pow_ne_top (by norm_num))).2
  rw [mul_comm, retained_uniform K c _ hq, retained_success]

/-- The same, indexed by `c : Fin n → Fin 12289`. -/
theorem hashLaw_uniform (n K : ℕ) (c : Fin n → Fin 12289) :
    hashLaw n K (some (List.ofFn fun i => (c i : ℕ))) = hashSucc n K / 12289 ^ n := by
  refine hashLaw_some n K _ (List.length_ofFn) fun x hx => ?_
  rw [List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  exact (c i).isLt

/-- Outside `[0, q)^n` the law vanishes (`hashToPoint_range`). -/
theorem hashLaw_some_eq_zero (n K : ℕ) (c : List ℕ)
    (hc : ¬ (c.length = n ∧ ∀ x ∈ c, x < 12289)) : hashLaw n K (some c) = 0 := by
  rw [hashLaw, PMF.map_apply]
  refine tsum_eq_zero_iff.2 fun tape => ?_
  rw [ite_eq_right]
  intro h
  exact hc (hashToPoint_range n K _ c h.symm)

/-- Target vectors as lists. -/
def ofTarget {n : ℕ} (c : Fin n → Fin 12289) : List ℕ := List.ofFn fun i => (c i : ℕ)

theorem ofTarget_injective (n : ℕ) : Function.Injective (@ofTarget n) := by
  intro a b h
  have h' := List.ofFn_injective h
  funext i
  exact Fin.ext (congrFun h' i)

theorem range_ofTarget (n : ℕ) (l : List ℕ) (hl : l.length = n ∧ ∀ x ∈ l, x < 12289) :
    l ∈ Set.range (@ofTarget n) := by
  obtain ⟨hlen, hq⟩ := hl
  subst hlen
  refine ⟨fun i => ⟨l[i.val], hq _ (List.getElem_mem _)⟩, ?_⟩
  apply List.ext_getElem <;> simp [ofTarget]

/-- Every expectation over the hash output splits into the `none` part and the uniform average. -/
theorem hashLaw_tsum (n K : ℕ) (φ : Option (List ℕ) → ℝ≥0∞) :
    ∑' o, hashLaw n K o * φ o = hashLaw n K none * φ none +
      hashSucc n K / 12289 ^ n * ∑ c : Fin n → Fin 12289, φ (some (List.ofFn fun i => (c i : ℕ))) := by
  rw [tsum_eq_add_tsum_ite none]
  congr 1
  rw [← (Option.some_injective (List ℕ)).tsum_eq ?supp]
  case supp =>
    intro o ho
    cases o with
    | none => simp at ho
    | some l => exact ⟨l, rfl⟩
  simp only [reduceCtorEq, ite_false]
  have e2 : ∑' l : List ℕ, hashLaw n K (some l) * φ (some l) =
      ∑' c : Fin n → Fin 12289, hashLaw n K (some (ofTarget c)) * φ (some (ofTarget c)) := by
    refine (Function.Injective.tsum_eq (ofTarget_injective n)
      (f := fun l => hashLaw n K (some l) * φ (some l)) ?_).symm
    intro l hl
    by_contra hr
    apply hl
    show hashLaw n K (some l) * φ (some l) = 0
    rw [hashLaw_some_eq_zero n K l (fun h => hr (range_ofTarget n l h)), zero_mul]
  rw [e2, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [show ofTarget c = List.ofFn (fun i => (c i : ℕ)) from rfl, hashLaw_uniform]

/-- Decoding fails (fewer than `n` accepted words) with probability `1 − hashSucc n K`. -/
theorem hashLaw_none (n K : ℕ) : hashLaw n K none = 1 - hashSucc n K := by
  have h := hashLaw_tsum n K (fun _ => 1)
  simp only [mul_one, PMF.tsum_coe, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [ENNReal.div_mul_cancel (pow_ne_zero _ (by norm_num)) (ENNReal.pow_ne_top (by norm_num))] at h
  exact ENNReal.eq_sub_of_add_eq (hashSucc_ne_top n K) h.symm

/-- The uniform decoder misses its target exactly when too few words are retained. -/
theorem hashSucc_shortage (n : ℕ) :
    (hashSucc n (2*n)).toReal = 1 - shortage n := by
  let w := fun i : ℕ => (2*n).choose i * 61445^i * 4091^(2*n-i)
  have H : hashCount n (2*n) + ∑ i ∈ Finset.range n, w i = 65536^(2*n) := by
    rw [← hashCount_zero, add_comm, hashCount, hashCount,
      show Finset.Icc n (2*n) = Finset.Ico n (2*n+1) by ext; simp,
      show Finset.Icc 0 (2*n) = Finset.range (2*n+1) by ext; simp]
    exact Finset.sum_range_add_sum_Ico w (by omega)
  have H' : (hashCount n (2*n) : ℝ) + ∑ i ∈ Finset.range n, (w i : ℝ) = 65536^(2*n) := by
    exact_mod_cast H
  have hs : shortage n = (∑ i ∈ Finset.range n, (w i : ℝ)) / 65536^(2*n) := by
    rw [shortage, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have e : (65536:ℝ)^(2*n) = 65536^i * 65536^(2*n-i) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    unfold w
    push_cast
    rw [e, div_pow, div_pow]
    ring
  rw [hashSucc, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, hs,
    eq_sub_iff_add_eq]
  norm_num only [ENNReal.toReal_ofNat]
  rw [← add_div, H', div_self (by positivity)]

/-- Uniform target coefficients, represented by the application's target constructor. -/
noncomputable def targets (n : ℕ) (target : List ℕ → SignTarget) : PMF SignTarget :=
  (PMF.ofFintype (fun _ : Fin n → Fin 12289 => ((12289 : ℝ≥0∞)^n)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by positivity) (by finiteness))).map (target ∘ ofTarget)

/-- Run the public decoder on the first 4n challenge bytes. -/
def fromBytes (n : ℕ) (target : List ℕ → SignTarget)
    (bytes : List ℕ) : Option SignTarget :=
  (hashToPoint n (2*n) (tapeStream bytes)).map target

theorem uniform_test (n : ℕ) (target : List ℕ → SignTarget)
    (Q : SignTarget → PMF CandidateOutcome) :
    testProb Q (fromBytes n target) (streamDist (4*n)) =
      shortage n + (1 - shortage n) * prob ((targets n target).bind Q) noSignature := by
  let k := fun a : Option (List ℕ) =>
    match a with
    | none => PMF.pure CandidateOutcome.retry
    | some l => Q (target l)
  have hk : (streamDist (4*n)).bind (DirectRetry.saltKernel Q (fromBytes n target)) =
      (hashLaw n (2*n)).bind k := by
    rw [hashLaw, PMF.bind_map, show 2*(2*n) = 4*n by omega]
    congr 1
    funext b
    simp only [Function.comp_apply, DirectRetry.saltKernel, fromBytes, k]
    cases hashToPoint n (2*n) (tapeStream b) <;> rfl
  have hnone : (k none).toOuterMeasure noSignature = 1 := by
    rw [PMF.toOuterMeasure_apply, tsum_eq_single CandidateOutcome.retry]
    · simp [k, Set.indicator, noSignature]
    · intro o ho
      simp [k, Set.indicator, PMF.pure_apply, ho]
  let V := ((targets n target).bind Q).toOuterMeasure noSignature
  have he : V = ((12289:ℝ≥0∞)^n)⁻¹ * ∑ c : Fin n → Fin 12289,
      (k (some (ofTarget c))).toOuterMeasure noSignature := by
    dsimp only [V, targets]
    rw [PMF.bind_map, PMF.toOuterMeasure_bind_apply, tsum_fintype, Finset.mul_sum]
    rfl
  have hs : ((hashLaw n (2*n)).bind k).toOuterMeasure noSignature =
      (1-hashSucc n (2*n)) + hashSucc n (2*n) * V := by
    rw [PMF.toOuterMeasure_bind_apply, hashLaw_tsum, hnone, mul_one, hashLaw_none,
      he, div_eq_mul_inv, mul_assoc]
    rfl
  have ht := hashSucc_ne_top n (2*n)
  rw [testProb, hk, prob, hs, ENNReal.toReal_add (by finiteness)
      (ENNReal.mul_ne_top ht (finite_event _ _)), ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le (hashSucc_le_one _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one, hashSucc_shortage, sub_sub_cancel]
  rfl

end Decoder

/-- A sufficient set of hypotheses for the one-query comparison with the
specified 4n-byte decoder. The uniform-input test probability and the
probability of a shortage are derived from the byte distribution. -/
theorem comparison_of_hash {n : ℕ} (I Q : SignTarget → PMF CandidateOutcome)
    (ctx : AttemptCtx) (F : List ℕ → List ℕ) (target : List ℕ → SignTarget)
    (htv : ∀ st, tvPMF (Q st) (I st) ≤ 1 / 2^33)
    (hideal : prob ((Decoder.targets n target).bind I) noSignature ≤ 2173 / 1000000)
    (hmatch : PrefixAgreement Q ctx F (Decoder.fromBytes n target))
    (hprf : |testProb Q (Decoder.fromBytes n target) ((streamDist saltLen).map F) -
      testProb Q (Decoder.fromBytes n target) (streamDist (4*n))| ≤ 1 / 2^16) :
    RetryComparison n (prob (saltAtt I ctx) {.retry}) (prob (saltAtt Q ctx) {.retry}) :=
  of_challenges I Q ctx F _ _ htv hideal
    ⟨shortage n, (shortage_le n).1, (shortage_le n).2, Decoder.uniform_test n target Q⟩
    hmatch hprf

/-! ### From conditional probabilities to the number of attempts per call -/

/-- Survival function after k attempts. A forced return or an arithmetic failure
can only decrease this function. -/
structure CallTail (reach : ℕ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ reach j
  first : reach 0 = 1
  retry : ∀ j, reach (j+1) ≤ reach j * (11/5000)

/-- Geometric upper bound on the probability that the call has not yet returned. -/
theorem CallTail.le_pow {reach : ℕ → ℝ} (h : CallTail reach) (k : ℕ) :
    reach k ≤ (11/5000:ℝ)^k := by
  induction k with
  | zero => rw [pow_zero, h.first]
  | succ k ih =>
    rw [pow_succ]
    exact (h.retry k).trans (mul_le_mul_of_nonneg_right ih (by norm_num))

theorem CallTail.summable {reach : ℕ → ℝ} (h : CallTail reach) : Summable reach := by
  exact Summable.of_nonneg_of_le h.nonneg h.le_pow
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- A call continues forever with probability zero. -/
theorem CallTail.limit {reach : ℕ → ℝ} (h : CallTail reach) :
    Filter.Tendsto reach Filter.atTop (nhds 0) :=
  h.summable.tendsto_atTop_zero

/-- The mean attempt count in tail-sum form. -/
theorem CallTail.mean {reach : ℕ → ℝ} (h : CallTail reach) :
    (∑' j, reach j) ≤ 1 / (1 - 11/5000) ∧ (∑' j, reach j) < 100221 / 100000 := by
  have H : (∑' j, reach j) ≤ 1 / (1 - 11/5000) := by
    calc
      _ ≤ ∑' j : ℕ, (11/5000:ℝ)^j := h.summable.tsum_le_tsum h.le_pow
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      _ = _ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num), one_div]
  exact ⟨H, H.trans_lt (by norm_num)⟩

/-- Bound the probability of reaching the final u64 index without evaluating a
power whose exponent is near 2^64. -/
theorem CallTail.counter {reach : ℕ → ℝ} (h : CallTail reach) :
    reach (2^64-1) ≤ 1 / 2^880 := by
  calc
    _ ≤ (11/5000:ℝ)^(2^64-1:ℕ) := h.le_pow _
    _ ≤ (11/5000:ℝ)^110 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    _ ≤ (1 / (2:ℝ)^8)^110 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = _ := by rw [div_pow, one_pow, ← pow_mul]

/-- An arithmetic failure may happen on any reached attempt; at the final counter
value the implementation returns failure even if the candidate tests would pass. -/
theorem CallTail.failure {reach arith : ℕ → ℝ} {pFail : ℝ} (h : CallTail reach)
    (hn : ∀ j, 0 ≤ arith j)
    (ha : ∀ j, arith j ≤ reach j * (1 / 2^869))
    (hcover : pFail ≤ (∑' j, arith j) + reach (2^64-1)) :
    pFail < 1 / 2 ^ 868 := by
  have hs := h.summable.mul_right (1 / (2:ℝ)^869)
  have ht := (Summable.of_nonneg_of_le hn ha hs).tsum_le_tsum ha hs
  rw [tsum_mul_right] at ht
  have hm := mul_le_mul_of_nonneg_right h.mean.1
    (show (0:ℝ) ≤ 1 / 2^869 by positivity)
  exact hcover.trans_lt ((add_le_add (ht.trans hm) h.counter).trans_lt (by norm_num))

end FalconQ64.Math.QueryRetry
