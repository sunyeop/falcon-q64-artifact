/-
If the budget is zero or every supported observer stops immediately,
the deployed, uniform, and ideal experiments agree exactly. These cases
need no signing-stream or hash-to-point hypotheses.
-/
import FalconQ64.Refine.ByteHybridGame

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust

open FalconQ64.Spec.PathDist (prob)
open FalconQ64.Math FalconQ64.Math.FullQueryProcess
open FalconQ64.Math.CheckedCalls (publicCalls)
open FalconQ64.Math.FullRetry (failedHistory)
open FalconQ64.Refine.RustQueries (Reply)

variable {Ω K R : Type} {n : ℕ}

namespace Public

variable (p : Public Ω n)

theorem deployed_idle (q : ℕ) (hs : ¬∃ ω, p.Starts q ω) :
    p.deployed q = p.freshBytes q ∧ p.deployed q = (p.reference q).map some := by
  have he : p.deployed q = p.freshBytes q := by
    rw [deployed, p.byteQueries_none q hs]
    apply map_congr_support
    intro ω hω
    have hi := p.byteIdle q ω hω (fun h => hs ⟨ω, h⟩)
    cases q with
    | zero => rfl
    | succ q =>
      have hs' := hi.resolve_left (Nat.succ_ne_zero q)
      simp only [deployedRun, publicCalls, hs', ite_true, Option.map_some]
  exact ⟨he, he.trans (p.byteQueries_vacuous q hs)⟩

theorem deployed_zero :
    p.deployed 0 = p.freshBytes 0 ∧ p.deployed 0 = (p.reference 0).map some :=
  p.deployed_idle 0 (fun ⟨_, h⟩ => (lt_irrefl 0) h.2.1)

theorem byteHybrid_idle (q : ℕ) (hs : ¬∃ ω, p.Starts q ω)
    (E : Set (Option (Ω × List Reply))) :
    p.byteAdvantage q E = 0 ∧ ∀ j, p.byteSingleAdvantage q j E = 0 := by
  have he (j : ℕ) : p.byteSingleAdvantage q j E = 0 := by
    apply p.byteSingleAdvantage_unused
    intro x hx hc
    obtain ⟨obs, h, _⟩ := p.byteChallenged_live q j x hx hc
    exact hs ⟨x.1, p.byte_live_starts q x.1 obs h⟩
  exact ⟨le_antisymm ((p.byteAdvantage_le_sum q E).trans (by simp [he])) (abs_nonneg _), he⟩

theorem deployed_idle_failures (q : ℕ) (hs : ¬∃ ω, p.Starts q ω) :
    prob (p.deployed q) (includeErrors {x | failedHistory x.2}) = 0 ∧
    prob (p.deployed q) {none} = 0 := by
  have hf : (fun ω : Ω => some (ω, ([] : List Reply))) ⁻¹'
      includeErrors {x | failedHistory x.2} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro ω hw
    simpa [failedHistory] using hw _ rfl
  have hn : (fun ω : Ω => some (ω, ([] : List Reply))) ⁻¹' {none} = ∅ := by
    ext
    simp
  rw [(p.deployed_idle q hs).1, p.byteQueries_none q hs, FullRegular.prob_map,
    FullRegular.prob_map, hf, hn]
  simp [prob]

end Public

namespace Forgery.Game

variable (g : Game K R n)

theorem completed_idle (q : ℕ) (hs : ¬∃ ω, g.api.Starts q ω) (verify : Verifier) :
    prob (g.api.deployed q) (g.completed verify) =
      prob (g.api.reference q) (g.forges verify) := by
  have he : some ⁻¹' g.completed verify = g.forges verify := by
    ext x
    exact g.some_completed verify x
  rw [(g.api.deployed_idle q hs).2, FullRegular.prob_map, he]

theorem completed_zero (verify : Verifier) :
    prob (g.api.deployed 0) (g.completed verify) =
      prob (g.api.reference 0) (g.forges verify) :=
  g.completed_idle 0 (fun ⟨_, h⟩ => (lt_irrefl 0) h.2.1) verify

end Forgery.Game
end FalconQ64.Refine.FullRust
