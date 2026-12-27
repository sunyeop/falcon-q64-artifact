/-
The two-step event bound (`distribution.tex` Lemma `lem:transfer`, eq. `security-transfer`) in
general form, and the integer-reference coupling with an abstract per-attempt error `ε`.

Paper: `distribution.tex` §`sec:event-transfer`:
  "Run a fixed adversary with the same key distribution, request rule, fresh-salt retry rule,
   output map, verifier and maximum number of attempts in all experiments. The uniform
   conditional bounds also apply to the joint experiment that includes the key and the
   adversary's independent coins." With `D_γ(V‖P) ≤ d_pre` and `D_β(Q‖V) ≤ d_f` bits and
  `P(F) ≤ 2^-λ`: `Q(F) ≤ 2^{-(λ-L)}`, `L_pre = λ/γ + (1-1/γ) d_pre`,
  `L = L_pre + (λ - L_pre)/β + ((β-1)/β) d_f`.
  Proof: Hölder `Q(E) ≤ (2^{d'} P(E))^{1-1/α}`, first P → V at order `γ`, then V → Q at `β`.
Paragraph "Ideal bounds stated before modular reconstruction": an ideal bound for the
integer-reconstruction signer is used after adding `N ε_n` to the ideal event probability
(`ε_n = 2^-871 / 2^-870` in the paper; here `ε` is a hypothesis).

Lean form: the environment `ω` (key on returned keys, adversary coins) has any distribution `μ : PMF Ω`;
for each `ω` the three transcript distributions `Q ω` (implemented), `V ω` (intermediate), `P ω` (ideal)
and the forgery event `F` (a set of pairs (ω, transcript): adversary output and verifier are
deterministic given ω and the transcript) are common objects; the per-environment divergence
bounds are hypotheses (`Math.DirectTransfer` discharges them for the SamplerZAC signer). The
first order is written `α` here (the paper's `γ`), bits.
Ideal security is not proved here: `hideal` is a hypothesis.

No Rust function. Python counterpart: the formula of `L` on random finite experiments, with
exact rationals at integer orders.
-/
import FalconQ64.Math.RenyiPath

namespace FalconQ64.Math

open FalconQ64.Spec.PathDist

/-- `L₀ = λ/α + ((α-1)/α) d` (the paper's `L_pre` with `α = γ`). -/
noncomputable def lossL0 (α lam d : ℝ) : ℝ := lam / α + (α - 1) / α * d

/-- `L = L₀ + (λ - L₀)/β + ((β-1)/β) d_f` (eq. `security-transfer`). -/
noncomputable def lossL (α β lam d df : ℝ) : ℝ :=
  lossL0 α lam d + (lam - lossL0 α lam d) / β + (β - 1) / β * df

theorem prob_nonneg {α : Type} (μ : PMF α) (E : Set α) : 0 ≤ prob μ E := ENNReal.toReal_nonneg

theorem prob_le_one {α : Type} (μ : PMF α) (E : Set α) : prob μ E ≤ 1 := by
  rw [prob_eq_massOn]
  have h := dens_isProb μ
  calc massOn (dens μ) E ≤ ∑' i, dens μ i :=
        (h.summable.indicator E).tsum_le_tsum
          (fun i => Set.indicator_le_self' (fun j _ => h.nonneg j) i) h.summable
    _ = 1 := h.tsum_one

/-- One Hölder step averaged over the environment: per-ω `D_α(A ω‖B ω) ≤ d` bits gives
`E_μ A(F_ω) ≤ 2^{d(1-1/α)} (E_μ B(F_ω))^{1-1/α}`. -/
theorem mix_event_transfer {Ω O : Type} (μ : PMF Ω) (A B : Ω → PMF (List O))
    (F : Set (Ω × List O)) {α d : ℝ} (hα : 1 < α)
    (hAB : ∀ ω, renyiBitPMF α (A ω) (B ω) ≤ d) (hac : ∀ ω, (A ω).support ⊆ (B ω).support)
    (hs : ∀ ω, Summable fun t => dens (A ω) t ^ α * dens (B ω) t ^ (1 - α)) :
    prob (experiment μ A) F ≤
      (2 : ℝ) ^ (d * (1 - 1 / α)) * (prob (experiment μ B) F) ^ (1 - 1 / α) := by
  have ha0 : 0 ≤ 1 - 1 / α := by
    have : 1 / α ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have ha1 : 1 - 1 / α ≤ 1 := by
    have : 0 ≤ 1 / α := by positivity
    linarith
  rw [prob_experiment, prob_experiment]
  refine mix_transfer μ (fun ω => prob (B ω) {t | (ω, t) ∈ F})
    (fun ω => prob (A ω) {t | (ω, t) ∈ F}) (by positivity) ha0 ha1
    (fun ω => ⟨prob_nonneg _ _, prob_le_one _ _⟩) (fun ω => ?_)
  have h := event_transfer_pmf hα (A ω) (B ω) (hac ω) (hs ω) (hAB ω) {t | (ω, t) ∈ F}
  rw [Real.mul_rpow (by positivity) (prob_nonneg _ _), ← Real.rpow_mul (by norm_num)] at h
  exact h

/-- Generic two-step transfer with a real ideal bound `pI` (used for the integer reference):
`Q(F) ≤ 2^{(1-1/β) d_f + (1-1/β)(1-1/α) d} · pI^{(1-1/α)(1-1/β)}`. -/
theorem forgery_transfer_of_le {Ω O : Type} (μ : PMF Ω) (Q V P : Ω → PMF (List O))
    (F : Set (Ω × List O)) {α β d df pI : ℝ} (hα : 1 < α) (hβ : 1 < β)
    (hVP : ∀ ω, renyiBitPMF α (V ω) (P ω) ≤ d) (hQV : ∀ ω, renyiBitPMF β (Q ω) (V ω) ≤ df)
    (hacVP : ∀ ω, (V ω).support ⊆ (P ω).support) (hacQV : ∀ ω, (Q ω).support ⊆ (V ω).support)
    (hsVP : ∀ ω, Summable fun t => dens (V ω) t ^ α * dens (P ω) t ^ (1 - α))
    (hsQV : ∀ ω, Summable fun t => dens (Q ω) t ^ β * dens (V ω) t ^ (1 - β))
    (hideal : prob (experiment μ P) F ≤ pI) :
    prob (experiment μ Q) F ≤
      (2 : ℝ) ^ ((1 - 1 / β) * df + (1 - 1 / β) * (1 - 1 / α) * d) *
        pI ^ ((1 - 1 / α) * (1 - 1 / β)) := by
  set a1 := 1 - 1 / α with ha1
  set a2 := 1 - 1 / β with ha2
  have ha1' : 0 ≤ a1 := by
    have : 1 / α ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have ha2' : 0 ≤ a2 := by
    have : 1 / β ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hVP' := mix_event_transfer μ V P F hα hVP hacVP hsVP
  have hQV' := mix_event_transfer μ Q V F hβ hQV hacQV hsQV
  have hpP := prob_nonneg (experiment μ P) F
  have hpV := prob_nonneg (experiment μ V) F
  have hpI : 0 ≤ pI := hpP.trans hideal
  have h1 : prob (experiment μ V) F ≤ (2 : ℝ) ^ (d * a1) * pI ^ a1 :=
    hVP'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpP hideal ha1') (by positivity))
  calc prob (experiment μ Q) F ≤ (2 : ℝ) ^ (df * a2) * (prob (experiment μ V) F) ^ a2 := hQV'
    _ ≤ (2 : ℝ) ^ (df * a2) * ((2 : ℝ) ^ (d * a1) * pI ^ a1) ^ a2 :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpV h1 ha2') (by positivity)
    _ = (2 : ℝ) ^ (a2 * df + a2 * a1 * d) * pI ^ (a1 * a2) := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hpI _), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul hpI, ← mul_assoc, ← Real.rpow_add (by norm_num)]
        congr 2; ring

/-- Environment average of a TV bound: if for every `ω` the two transcript distributions are within `δ`,
the joint-experiment event probabilities differ by at most `δ`. -/
theorem prob_experiment_le_add {Ω O : Type} (μ : PMF Ω) (P P' : Ω → PMF (List O))
    (F : Set (Ω × List O)) {δ : ℝ} (htv : ∀ ω, tvPMF (P ω) (P' ω) ≤ δ) :
    prob (experiment μ P) F ≤ prob (experiment μ P') F + δ := by
  rw [prob_experiment, prob_experiment]
  have hμ := dens_isProb μ
  have hb : ∀ (R : Ω → PMF (List O)), Summable fun ω => dens μ ω * prob (R ω) {t | (ω, t) ∈ F} :=
    fun R => Summable.of_nonneg_of_le (fun ω => mul_nonneg (hμ.nonneg ω) (prob_nonneg _ _))
      (fun ω => by nlinarith [hμ.nonneg ω, prob_le_one (R ω) {t | (ω, t) ∈ F}]) hμ.summable
  have hpt : ∀ ω, dens μ ω * prob (P ω) {t | (ω, t) ∈ F} ≤
      dens μ ω * prob (P' ω) {t | (ω, t) ∈ F} + dens μ ω * δ := by
    intro ω
    have h := massOn_le_add_tvDist (dens (P ω)) (dens (P' ω)) (dens_isProb _) (dens_isProb _)
      {t | (ω, t) ∈ F}
    rw [← prob_eq_massOn, ← prob_eq_massOn] at h
    have h2 : prob (P ω) {t | (ω, t) ∈ F} ≤ prob (P' ω) {t | (ω, t) ∈ F} + δ :=
      h.trans (by have := htv ω; unfold tvPMF at this; linarith)
    nlinarith [hμ.nonneg ω]
  calc ∑' ω, dens μ ω * prob (P ω) {t | (ω, t) ∈ F}
      ≤ ∑' ω, (dens μ ω * prob (P' ω) {t | (ω, t) ∈ F} + dens μ ω * δ) :=
        (hb P).tsum_le_tsum hpt ((hb P').add (hμ.summable.mul_right δ))
    _ = ∑' ω, dens μ ω * prob (P' ω) {t | (ω, t) ∈ F} + δ := by
        rw [(hb P').tsum_add (hμ.summable.mul_right δ), tsum_mul_right, hμ.tsum_one, one_mul]

/-- Integer-reference coupling (`distribution.tex`, paragraph "Ideal bounds stated before modular
reconstruction"), abstract `ε`: if every
attempt's distribution under the implementation's output map and under integer reconstruction are within
`ε` (e.g. they agree on a good event of mass `≥ 1 - ε`, `tvDist_pushR_disagree`), then over
`N` attempts with a common request rule `P(F) ≤ P_int(F) + N ε`. -/
theorem integer_reference_coupling {Ω T O : Type} (μ : PMF Ω) (req : Ω → List O → Option T)
    (att attInt : Ω → T → PMF O) (pad : O) (N : ℕ) (F : Set (Ω × List O)) {ε : ℝ} (hε : 0 ≤ ε)
    (hatt : ∀ ω tg, tvPMF (att ω tg) (attInt ω tg) ≤ ε) :
    prob (experiment μ fun ω => transcriptDist (req ω) (att ω) pad N) F ≤
      prob (experiment μ fun ω => transcriptDist (req ω) (attInt ω) pad N) F + N * ε := by
  exact prob_experiment_le_add μ _ _ F (fun ω =>
    transcript_tv_le hε (req ω) (att ω) (attInt ω) pad N (hatt ω))

/-- The two-step event bound with an ideal bound stated for the integer-reconstruction signer:
`P_int(F) ≤ 2^-λ` and the coupling give the implemented bound with `pI = 2^-λ + N ε`. -/
theorem forgery_transfer_integer {Ω T O : Type} (μ : PMF Ω) (req : Ω → List O → Option T)
    (attQ attV attP attInt : Ω → T → PMF O) (pad : O) (N : ℕ) (F : Set (Ω × List O))
    {α β lam d df ε : ℝ} (hα : 1 < α) (hβ : 1 < β) (hε : 0 ≤ ε)
    (hVP : ∀ ω, renyiBitPMF α (transcriptDist (req ω) (attV ω) pad N)
      (transcriptDist (req ω) (attP ω) pad N) ≤ d)
    (hQV : ∀ ω, renyiBitPMF β (transcriptDist (req ω) (attQ ω) pad N)
      (transcriptDist (req ω) (attV ω) pad N) ≤ df)
    (hacVP : ∀ ω, (transcriptDist (req ω) (attV ω) pad N).support ⊆
      (transcriptDist (req ω) (attP ω) pad N).support)
    (hacQV : ∀ ω, (transcriptDist (req ω) (attQ ω) pad N).support ⊆
      (transcriptDist (req ω) (attV ω) pad N).support)
    (hsVP : ∀ ω, Summable fun t => dens (transcriptDist (req ω) (attV ω) pad N) t ^ α *
      dens (transcriptDist (req ω) (attP ω) pad N) t ^ (1 - α))
    (hsQV : ∀ ω, Summable fun t => dens (transcriptDist (req ω) (attQ ω) pad N) t ^ β *
      dens (transcriptDist (req ω) (attV ω) pad N) t ^ (1 - β))
    (hatt : ∀ ω tg, tvPMF (attP ω tg) (attInt ω tg) ≤ ε)
    (hideal : prob (experiment μ fun ω => transcriptDist (req ω) (attInt ω) pad N) F ≤
      (2 : ℝ) ^ (-lam)) :
    prob (experiment μ fun ω => transcriptDist (req ω) (attQ ω) pad N) F ≤
      (2 : ℝ) ^ ((1 - 1 / β) * df + (1 - 1 / β) * (1 - 1 / α) * d) *
        ((2 : ℝ) ^ (-lam) + N * ε) ^ ((1 - 1 / α) * (1 - 1 / β)) := by
  have hc := integer_reference_coupling μ req attP attInt pad N F hε hatt
  have hideal' : prob (experiment μ fun ω => transcriptDist (req ω) (attP ω) pad N) F ≤
      (2 : ℝ) ^ (-lam) + N * ε := hc.trans (by linarith)
  exact forgery_transfer_of_le μ _ _ _ F hα hβ hVP hQV hacVP hacQV hsVP hsQV hideal'

end FalconQ64.Math
