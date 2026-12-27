/-
Change only the common law of the private environment and adversary coins.
The request rule, both signers, the keys and the stopping rule stay fixed.
-/
import FalconQ64.Refine.FullExternal
import FalconQ64.Math.FullMixtureLaw

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Public

open FalconQ64.Spec.PathDist (prob)
open FalconQ64.Math.FullQueryProcess (stoppedCalls)
open FalconQ64.Math.FullMixture (PairTransfer pair pair_prob pair_support)
open FalconQ64.Math.ForgeryBound (lamTable)
open FalconQ64.Cert.FullQueryLoss (lossLimit)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω : Type} {n : ℕ} (p : Public Ω n)

def reweight (ν : PMF Ω) : Public Ω n := { p with coins := ν }

noncomputable def fixedAt (ω : Ω) : Public Ω n := p.reweight (PMF.pure ω)

theorem reference_reweight (ν : PMF Ω) (q : ℕ) :
    (p.reweight ν).reference q = ν.bind fun ω => (p.fixedAt ω).reference q := by
  unfold reference stoppedCalls Spec.PathDist.experiment
  apply congrArg (PMF.bind ν)
  funext ω
  rw [show (p.fixedAt ω).coins = PMF.pure ω from rfl, PMF.pure_bind]
  rfl

theorem fresh_reweight (ν : PMF Ω) (q : ℕ) :
    (p.reweight ν).freshBytes q = ν.bind fun ω => (p.fixedAt ω).freshBytes q := by
  unfold freshBytes Experiment.environments Spec.PathDist.experiment
  rw [PMF.map_bind]
  apply congrArg (PMF.bind ν)
  funext ω
  rw [show (p.fixedAt ω).experiment.coins = PMF.pure ω from rfl, PMF.pure_bind]
  rfl

theorem deployed_reweight (ν : PMF Ω) (q : ℕ) :
    (p.reweight ν).deployed q = ν.bind fun ω => (p.fixedAt ω).deployed q := by
  unfold deployed
  simp only [show ∀ ω, (p.fixedAt ω).coins = PMF.pure ω from fun _ => rfl, PMF.pure_map]
  rfl

/-- Reachability on a chosen environment has the same definition after
reweighting. The only changing condition is membership in the support. -/
theorem hashCalls_reweight (ν : PMF Ω) (q : ℕ)
    (h : ∀ ω ∈ ν.support, (p.fixedAt ω).HashCalls q) :
    (p.reweight ν).HashCalls q := by
  have reached (ω : Ω) (obs : List Reply) (hl : (p.reweight ν).ByteLive q ω obs) :
      (p.fixedAt ω).ByteLive q ω obs :=
    ⟨by simp [fixedAt, reweight], hl.2⟩
  exact ⟨fun ω obs hl => (h ω hl.1).terminates ω obs (reached ω obs hl),
    fun ω obs hl => (h ω hl.1).test ω obs (reached ω obs hl)⟩

theorem hashCalls_pair (q : ℕ) {x y : Ω}
    (hx : (p.fixedAt x).HashCalls q) (hy : (p.fixedAt y).HashCalls q)
    (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (p.reweight (pair x y t ht hu)).HashCalls q := by
  apply p.hashCalls_reweight
  intro ω hω
  rcases pair_support x y t ht hu hω with rfl | rfl
  · exact hx
  · exact hy

/-- The full comparison for a two-point common draw. Neither endpoint
individually has to meet the ideal probability bound. -/
theorem pair_transfer (hn : n = 512 ∨ n = 1024) (q : ℕ) (hq : q ≤ 2^64)
    (F : Set (Ω × List Reply)) (E : Set (Option (Ω × List Reply)))
    (hE : E ⊆ includeErrors F) (lam : ℝ) (hlam : lam ∈ Set.Icc 0 (lamTable n)) :
    PairTransfer (fun ω => (p.fixedAt ω).HashCalls q)
      (fun ω => prob ((p.fixedAt ω).reference q) F)
      (fun ω => prob ((p.fixedAt ω).freshBytes q) E)
      ((2 : ℝ)^(-lam)) ((2 : ℝ)^(-(lam - lossLimit n))) := by
  intro x hx y hy t ht hu hi
  let ν := pair x y t ht hu
  have hp : prob ((p.reweight ν).reference q) F ≤ (2 : ℝ)^(-lam) := by
    rw [reference_reweight, pair_prob]
    exact hi
  have ha := ((p.reweight ν).hashCalls_iff q).mp (p.hashCalls_pair q hx hy t ht hu)
  have hb := (p.reweight ν).freshBytes_bound_on_calls hn q hq ha F lam hlam hp
  have hr : prob ((p.reweight ν).freshBytes q) E ≤ (2 : ℝ)^(-(lam - lossLimit n)) :=
    (Math.TargetCoset.a6_prob_mono _ hE).trans hb
  rw [fresh_reweight, pair_prob] at hr
  exact hr

end FalconQ64.Refine.FullRust.Public
