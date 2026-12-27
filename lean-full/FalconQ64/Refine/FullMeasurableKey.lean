/-
A private signing tape can be nonatomic too. At any one history only
the registered key and the seed of the next call are needed. Neither
the complete private tape nor the adversary's tape needs countable range.
-/
import FalconQ64.Refine.FullMeasurableGame

set_option autoImplicit false

namespace FalconQ64.Refine.FullRust.Forgery

open Aeneas Aeneas.Std
open MeasureTheory
open FalconQ64.Spec.DirectSigner (bytesOf)
open FalconQ64.Math.FullMeasurable (Fibers)
open FalconQ64.Math.FullRetry (failedHistory)
open FalconQ64.Refine.RustQueries (Reply)

variable {n : ℕ} {X : List ℕ → ℕ → ℕ}

theorem input_countable : Countable (KeyInput n X) := by
  let enc := fun x : KeyInput n X => (bytesOf x.raw.val, x.f, x.g, x.F, x.G)
  have hinj : Function.Injective enc := by
    rintro ⟨s, f, g, F, G, _, _, _, _⟩ ⟨s', f', g', F', G', _, _, _, _⟩ he
    simp only [enc, Prod.mk.injEq] at he
    obtain ⟨hs, rfl, rfl, rfl, rfl⟩ := he
    have heq : s = s' := ReaderModel.slice_ext hs
    subst s'
    rfl
  exact hinj.countable

theorem seed_countable : Countable (Std.Array Std.U8 40#usize) := by
  have hi : Function.Injective (fun z : Std.U8 => z.val) :=
    fun _ _ h => UScalar.eq_of_val_eq h
  let _ : Countable Std.U8 := hi.countable
  have hj : Function.Injective (fun z : Std.Array Std.U8 40#usize => z.val) := by
    intro x y h
    apply Std.Array.ext
    exact h
  exact hj.countable

namespace Game

variable {K R : Type} [MeasurableSpace K] [MeasurableSpace R] (g : Game K R n)

/-- A single registered key and each finite seed are discrete observations
of the private randomness. The seeds can have arbitrary dependencies. -/
structure MeasurableSecrets (g : Game K R n) : Prop where
  key : Fibers g.key
  seed : ∀ i, Fibers (fun k => g.seed k i)

variable {g} (hk : g.MeasurableSecrets)
include hk

theorem MeasurableSecrets.public_key :
    Fibers (fun ω : K × R => g.pk ω.1) := by
  let _ : Countable (KeyInput n g.X) := input_countable
  have h : Fibers (fun ω : K × R => g.key ω.1) :=
    fun k => (hk.key k).preimage measurable_fst
  apply h.factor
  intro x y he
  unfold pk
  rw [he]

theorem MeasurableSecrets.actions (h : g.adversary.MeasurableActions) :
    g.api.Actions (fun ys ω =>
      ((g.key ω.1, g.seed ω.1 ys.length), g.adversary.ask (g.pk ω.1) ω.2 ys)) := by
  constructor
  · intro ys
    refine hk.public_key.bind (fun pk ω => g.adversary.stop pk ω.2 ys) ?_
    exact fun pk b => (h.stop pk ys b).preimage measurable_snd
  · intro ys
    have hkey : Fibers (fun ω : K × R => g.key ω.1) :=
      fun k => (hk.key k).preimage measurable_fst
    have hseed : Fibers (fun ω : K × R => g.seed ω.1 ys.length) :=
      fun z => (hk.seed ys.length z).preimage measurable_fst
    refine (hkey.prod hseed).prod
      (hk.public_key.bind (fun pk ω => g.adversary.ask pk ω.2 ys) ?_)
    exact fun pk z => (h.ask pk ys z).preimage measurable_snd
  · intro ys x y he
    obtain ⟨hp, hq⟩ := Prod.mk.inj he
    exact ⟨(Prod.mk.inj hp).1, congrArg₂ Query.request hq (Prod.mk.inj hp).2⟩

theorem MeasurableSecrets.forges_sections (verify : Verifier)
    (h : g.adversary.MeasurableActions) (ys : List Reply) :
    MeasurableSet {ω | (ω, ys) ∈ g.forges verify} := by
  refine hk.public_key.select (fun pk ω => g.adversary.Wins pk ω.2 verify ys) ?_
  exact fun pk => (h.wins pk verify ys).preimage measurable_snd

/-- Both coin spaces and their common probability law are unrestricted.
The premises concern only finite data observed at a single history. -/
theorem MeasurableSecrets.events (q : ℕ) (μ : Measure (K × R)) (verify : Verifier)
    (h : g.adversary.MeasurableActions) : g.Events q μ verify := by
  let _ : Countable Query := query_countable
  let _ : Countable (KeyInput n g.X) := input_countable
  let _ : Countable (Std.Array Std.U8 40#usize) := seed_countable
  have ha := hk.actions h
  have hc : Public.Sections (g.completed verify) := by
    rintro (_ | ys)
    · simp
    · simpa only [Option.map_some, some_completed] using hk.forges_sections verify h ys
  refine ⟨(ha.ideal q _ (hk.forges_sections verify h)).aemeasurable,
    ha.event q μ _ hc, ha.event q μ _ ?_, ha.event q μ _ ?_⟩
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
