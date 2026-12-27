/-
From action fibers of an adaptive adversary to all the conditional
probabilities of the averaged forgery game. The random tape R can be
an arbitrary measurable space. No measure on a function space of
adaptive strategies is needed.
-/
import FalconQ64.Refine.FullMeasurablePublic
import FalconQ64.Refine.ReaderModel

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Forgery

open MeasureTheory
open FalconQ64.Math.FullMeasurable (Fibers)
open FalconQ64.Math.FullRetry (failedHistory)
open FalconQ64.Spec.DirectSigner (bytesOf)
open FalconQ64.Refine.RustQueries (Reply)

/-- Rust byte slices are determined by their finite byte lists. -/
theorem query_countable : Countable Query := by
  have hinj : Function.Injective Query.pair := by
    rintro ⟨m, c, h⟩ ⟨m', c', h'⟩ he
    obtain ⟨hm, hc⟩ := Prod.mk.inj he
    have em : m = m' := ReaderModel.slice_ext hm
    have ec : c = c' := ReaderModel.slice_ext hc
    subst m' c'
    rfl
  exact hinj.countable

theorem guess_countable : Countable Guess := by
  let _ : Countable Query := query_countable
  have hinj : Function.Injective (fun g : Guess => (g.query, bytesOf g.signature.val)) := by
    rintro ⟨q, s⟩ ⟨q', s'⟩ he
    obtain ⟨hq, hs⟩ := Prod.mk.inj he
    have es : s = s' := ReaderModel.slice_ext hs
    exact congrArg₂ Guess.mk hq es
  exact hinj.countable

variable {R : Type} [MeasurableSpace R]

/-- At each public key and fixed history the preimage of each action
must be measurable. No condition compares distinct histories. -/
structure Adversary.MeasurableActions (a : Adversary R) : Prop where
  ask : ∀ pk ys, Fibers (fun r => a.ask pk r ys)
  stop : ∀ pk ys, Fibers (fun r => a.stop pk r ys)
  output : ∀ pk ys, Fibers (fun r => a.output pk r ys)

namespace Adversary.MeasurableActions

variable {a : Adversary R} (h : a.MeasurableActions)
include h

/-- Previously asked pairs include calls answered with failure. -/
theorem asked (pk : List ℕ) (ys : List Reply) (x : MessageContext) :
    MeasurableSet {r | a.Asked pk r ys x} := by
  let _ : Countable Query := query_countable
  unfold Adversary.Asked
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  by_cases hi : i < ys.length
  · have he := (h.ask pk (ys.take i)).factor (fun r => (a.ask pk r (ys.take i)).pair)
      (fun _ _ eq => congrArg Query.pair eq) x
    simpa [hi] using he
  · simp [hi]

/-- The verification predicate receives countable data fixed inside
each output fiber, so it needs no additional measurability premise. -/
theorem wins (pk : List ℕ) (verify : Verifier) (ys : List Reply) :
    MeasurableSet {r | a.Wins pk r verify ys} := by
  let _ : Countable Guess := guess_countable
  apply (h.output pk ys).select (fun z r => ∃ g, z = some g ∧
    ¬a.Asked pk r ys g.query.pair ∧ verify pk g.query.pair (bytesOf g.signature.val))
  rintro (_ | g)
  · simp
  · by_cases hv : verify pk g.query.pair (bytesOf g.signature.val)
    · have he : MeasurableSet {r | ¬a.Asked pk r ys g.query.pair} :=
        (h.asked pk ys g.query.pair).compl
      simpa [hv] using he
    · simp [hv]

end Adversary.MeasurableActions

namespace Game

variable {K : Type} [MeasurableSpace K] [MeasurableSingletonClass K] [Countable K]
  {n : ℕ} (g : Game K R n)

omit [Countable K] in
private theorem key_fibers : Fibers (Prod.fst : K × R → K) :=
  fun k => (measurableSet_singleton k).preimage measurable_fst

/-- The secret fixes the registered key and the seed at this index.
Only the public request may still depend on the adversary's coins. -/
theorem actions (h : g.adversary.MeasurableActions) :
    g.api.Actions (fun ys ω => (ω.1, g.adversary.ask (g.pk ω.1) ω.2 ys)) := by
  constructor
  · intro ys
    refine key_fibers.bind (fun k ω => g.adversary.stop (g.pk k) ω.2 ys) ?_
    exact fun k b => (h.stop (g.pk k) ys b).preimage measurable_snd
  · intro ys
    refine key_fibers.prod (key_fibers.bind (fun k ω => g.adversary.ask (g.pk k) ω.2 ys) ?_)
    exact fun k z => (h.ask (g.pk k) ys z).preimage measurable_snd
  · intro ys x y he
    obtain ⟨hk, hq⟩ := Prod.mk.inj he
    exact ⟨congrArg g.key hk, congrArg₂ Query.request hq
      (congrArg (fun k => g.seed k ys.length) hk)⟩

theorem forges_sections (verify : Verifier) (h : g.adversary.MeasurableActions)
    (ys : List Reply) : MeasurableSet {ω | (ω, ys) ∈ g.forges verify} := by
  refine key_fibers.select (fun k ω => g.adversary.Wins (g.pk k) ω.2 verify ys) ?_
  exact fun k => (h.wins (g.pk k) verify ys).preimage measurable_snd

theorem completed_sections (verify : Verifier) (h : g.adversary.MeasurableActions) :
    Public.Sections (g.completed verify) := by
  rintro (_ | ys)
  · simp
  · simpa only [Option.map_some, some_completed] using g.forges_sections verify h ys

/-- All the scalar hypotheses of Game.average hold for any measure on
the product, without independence, finiteness or support conditions. -/
theorem events_of_measurable (q : ℕ) (μ : Measure (K × R)) (verify : Verifier)
    (h : g.adversary.MeasurableActions) : g.Events q μ verify := by
  let _ : Countable Query := query_countable
  have ha := g.actions h
  refine ⟨(ha.ideal q _ (g.forges_sections verify h)).aemeasurable,
    ha.event q μ _ (g.completed_sections verify h), ha.event q μ _ ?_, ha.event q μ _ ?_⟩
  · rintro (_ | ys)
    · simp [Public.includeErrors]
    · change MeasurableSet {ω : K × R | some (ω, ys) ∈
        Public.includeErrors {x | failedHistory x.2}}
      have he (ω : K × R) : some (ω, ys) ∈
          Public.includeErrors {x | failedHistory x.2} ↔ failedHistory ys :=
        ⟨fun h => h _ rfl, fun h z hz => Option.some.inj hz ▸ h⟩
      simp_rw [he]
      by_cases hy : failedHistory ys <;> simp [hy]
  · rintro (_ | ys) <;> simp

end Game
end FalconQ64.Refine.FullRust.Forgery
