/-
Bounds under the local assumptions only. The independent byte test
is the reference distribution for the SHAKE distinguishing term.
-/
import FalconQ64.Refine.ByteReach

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public

open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Math FalconQ64.Math.FullQueryProcess FalconQ64.Math.FullSigningQueries
open FalconQ64.Math.FullRetry (rowDist failedHistory executeWithExit)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω : Type} {n : ℕ} (p : Public Ω n)

theorem freshBytes_bound_on_calls (hn : n = 512 ∨ n = 1024)
    (q : ℕ) (hq : q ≤ 2^64) (h : p.OnByteCalls q)
    (F : Set (Ω × List Reply)) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n))
    (hideal : prob (p.reference q) F ≤ (2 : ℝ)^(-lam)) :
    prob (p.freshBytes q) (includeErrors F) ≤ (2 : ℝ)^(-(lam - lossLimit n)) := by
  by_cases has : ∃ ω, p.Starts q ω
  · obtain ⟨d, hd⟩ := has
    rw [p.byte_reference_complete q d] at hideal
    rw [p.byteQueries_complete q d]
    exact (p.byte_complete q d).freshBytes_bound hn (p.byte_completed_assumptions q d hd h)
      q hq F lam hlam hideal
  · have he : some ⁻¹' includeErrors F = F := by
      ext y
      exact ⟨fun h => h y rfl, fun hy w hw => Option.some.inj hw ▸ hy⟩
    rw [p.byteQueries_vacuous q has, FullRegular.prob_map, he]
    have hl : 0 ≤ lossLimit n := by unfold lossLimit; split <;> norm_num
    exact hideal.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

theorem freshBytes_failures_on_calls (q : ℕ) (h : p.OnByteCalls q) :
    prob (p.freshBytes q) (includeErrors {x | failedHistory x.2}) ≤
      (q : ℝ) * (1 / 2^868) ∧
    prob (p.freshBytes q) {none} ≤ (q : ℝ) * byteBudget n := by
  by_cases has : ∃ ω, p.Starts q ω
  · obtain ⟨d, hd⟩ := has
    have hc := p.byte_completed_assumptions q d hd h
    rw [p.byteQueries_complete q d]
    exact ⟨freshBytes_failure _ hc q, freshBytes_error _ hc q⟩
  · have he : (fun ω : Ω => some (ω, ([] : List Reply))) ⁻¹'
        includeErrors {x | failedHistory x.2} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro ω hw
      simpa [failedHistory] using hw _ rfl
    have he' : (fun ω : Ω => some (ω, ([] : List Reply))) ⁻¹' {none} = ∅ := by
      ext
      simp
    rw [p.byteQueries_none q has, FullRegular.prob_map, FullRegular.prob_map, he, he']
    have hpos : 0 ≤ byteBudget n := by unfold byteBudget; positivity
    simp [prob, mul_nonneg (Nat.cast_nonneg q) hpos]

/-- The checked-error event is separate from ordinary failed signatures.
Multiple calls reuse the key and use independent tapes. -/
theorem freshBytes_fault_window (q : ℕ) (hq : q ≤ 2^64) (h : p.OnByteCalls q) :
    prob (p.freshBytes q) {none} ≤
      (2 : ℝ)^(-(if n = 512 then 8146199/100 else 3940599/100 : ℝ)) := by
  have hq' : (q : ℝ) ≤ (2 : ℝ) ^ (64 : ℕ) := by exact_mod_cast hq
  refine (p.freshBytes_failures_on_calls q h).2.trans ?_
  rw [byteBudget, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hq' ReconstructionExecution.multiplier_le (by norm_num) (by positivity))
    (by positivity)).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  refine le_of_eq (congrArg (fun x : ℝ => (2 : ℝ) ^ x) ?_)
  unfold Math.ReconstructionError.exponent
  split <;> norm_num

theorem freshBytes_call (q : ℕ) (h : p.OnByteCalls q) (ω : Ω) (obs : List Reply)
    (hl : p.ByteLive q ω obs) :
    FullRetry.ApiSuccess n
      ((rowDist (tapes (p.experiment.key ω) 0)).map (p.byteReply ω obs)) ∧
    FullRetry.PublicSuccess (FullRetry.publicTrace (p.byteSteps ω obs) ()) := by
  have hs := p.byte_live_starts q ω obs hl
  have hc := p.byte_completed_assumptions q ω hs h
  constructor
  · have hx := ((p.byte_complete q ω).freshBytes_success hc ω obs).1
    rw [p.byte_key_at q ω ω hs, ← p.byte_reply_at q ω ω obs hl] at hx
    exact hx
  · let e := p.experiment
    exact FullRetry.public_success_of_tv (e.returned ω) (e.paths ω) (e.paths_bound ω)
      e.X (e.M ω obs) (h.terminates ω obs hl) (h.one_query ω obs hl)
      _ (p.byte_tv ω obs) _

end FalconQ64.Refine.FullRust.Public
