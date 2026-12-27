/-
Use the extracted LeafGroup.draw on every pair of a candidate, with the
mathematical signing traversal supplying the two center words and leaf width.
This isolates the sampler's contribution. The separate walk refinement
identifies the computed parameters of the Rust traversal.
-/
import FalconQ64.Refine.IndependentPolicy
import FalconQ64.Refine.IndependentStream
import FalconQ64.Math.IndependentCandidate

set_option autoImplicit false

namespace FalconQ64.Refine.IndependentPath

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.Walk
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Spec.Output (CandidateOutcome)
open FalconQ64.Spec.SignAttempt (SignTarget candidateMap)
open FalconQ64.Spec.DirectSigner (streamDelivers)
open FalconQ64.Spec.IndependentGroup
open FalconQ64.Spec.IndependentSigner (directStreamLen distQd attQd directStreamAttempt)
open FalconQ64.Math.DirectTransfer (polOf polOf_admitted liftZ)
open FalconQ64.Math.IndependentCandidate (blockOut candFrom candBlocks candPath evalCandidate
  candPath_dist evalCandidate_dist ofList_take_append directStreamAttempt_eval)
open FalconQ64.Refine.IndependentBound (wordPolicy policy_wordPolicy)
open FalconQ64.Refine.IndependentReader (readerSteps readerBlock_eq tapeOf)
open FalconQ64.Refine.IndependentStream (consumed_bytes map_eq_on_support)

variable {xof : Spec.Expand.Xof} {tabs : Spec.Expand.Tables} {Pw : ℕ → ℤ} {S : Tables}
  {compact : Bool} {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}
  {t : Storage.ExpandedKey}

/-- For each new block retain all earlier integer outputs and both states
returned by the previous block. Slot 0 starts a new read every 32 pairs. -/
noncomputable def readBlocks (hs : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) : ℕ → List ℤ → signing.LeafGroup → shake.Shake256Reader →
      Result (List ℤ × signing.LeafGroup × shake.Shake256Reader)
  | 0, H, group, r => ok (H, group, r)
  | b + 1, H, group, r => do
    let words := wordPolicy (polOf S t tg H) (polOf_admitted hs tg H)
    let next ← readerSteps words group r 32
    readBlocks hs tg b (H ++ liftZ S t tg H next.1) next.2.1 next.2.2

/-- A pointwise equality for every block count, every earlier history and
every unread suffix. Only the required 640 bytes per block are consumed. -/
theorem readBlocks_eq (hs : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) : ∀ (b : ℕ) (H : List ℤ) (group : signing.LeafGroup)
    (r : shake.Shake256Reader) (u tail : List ℕ), group.logn.val = t.logn →
    u.length = blockBytes * b → streamDelivers r (u ++ tail) →
    ∃ group' r', readBlocks hs tg b H group r = ok (candFrom S t tg b H u, group', r') ∧
      group'.logn.val = t.logn ∧ streamDelivers r' tail
  | 0, H, group, r, u, tail, hg, hu, hr => by
    have he : u = [] := List.length_eq_zero_iff.mp (by simpa using hu)
    exact ⟨group, r, rfl, hg, by simpa [he] using hr⟩
  | b+1, H, group, r, u, tail, hg, hu, hr => by
    rw [Nat.mul_succ] at hu
    have hlen : blockBytes ≤ u.length := by omega
    have hlog : group.logn.val = 9 ∨ group.logn.val = 10 := by
      rw [hg, hs.logn_eq]
      rcases hs.key.deg with rfl | rfl <;> decide
    have hr' : streamDelivers r
        (tapeOf (Block640.ofList u) ++ (u.drop blockBytes ++ tail)) := by
      rw [← ofList_take_append u tail hlen,
        consumed_bytes group r _ hr (by simp only [List.length_append]; omega),
        ← List.drop_append_of_le_length hlen, List.take_append_drop]
      exact hr
    obtain ⟨group₁, r₁, hs₁, hlog₁, hr₁, _⟩ :=
      readerBlock_eq (wordPolicy (polOf S t tg H) (polOf_admitted hs tg H)) group r
        (Block640.ofList u) (u.drop blockBytes ++ tail) hlog hr'
    rw [policy_wordPolicy, hg] at hs₁
    obtain ⟨group₂, r₂, hs₂, hlog₂, hr₂⟩ :=
      readBlocks_eq hs tg b (H ++ blockOut S t tg H (Block640.ofList u)) group₁ r₁
        (u.drop blockBytes) tail (by rw [hlog₁, hg]) (by rw [List.length_drop]; omega) hr₁
    refine ⟨group₂, r₂, ?_, hlog₂, hr₂⟩
    rw [readBlocks, hs₁, bind_ok]
    exact hs₂

/-- The sampler for a candidate before the range and reconstruction tests. -/
noncomputable def readPath (hs : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) (group : signing.LeafGroup) (r : shake.Shake256Reader) :
    Result (List ℤ) := do
  let out ← readBlocks hs tg (candBlocks t.n) [] group r
  ok out.1

theorem readPath_eq (hs : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) (group : signing.LeafGroup) (r : shake.Shake256Reader) (u tail : List ℕ)
    (hg : group.logn.val = t.logn) (hu : u.length = directStreamLen t.n)
    (hr : streamDelivers r (u ++ tail)) :
    readPath hs tg group r = ok (candPath S t tg u) := by
  obtain ⟨_, _, he, _⟩ := readBlocks_eq hs tg (candBlocks t.n) [] group r u tail hg hu hr
  rw [readPath, he, bind_ok]
  rfl

/-- Apply the mathematical reconstruction and candidate tests to these
actual leaf outputs, keeping Aeneas failure distinct from a candidate retry. -/
noncomputable def readCandidate (hs : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (st : SignTarget) (group : signing.LeafGroup) (r : shake.Shake256Reader) :
    Result CandidateOutcome := do
  let zs ← readPath hs st.tg group r
  ok (candidateMap S t st zs)

theorem readCandidate_eq (hs : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (st : SignTarget) (group : signing.LeafGroup) (r : shake.Shake256Reader) (u tail : List ℕ)
    (hg : group.logn.val = t.logn) (hu : u.length = directStreamLen t.n)
    (hr : streamDelivers r (u ++ tail)) :
    readCandidate hs st group r = ok (evalCandidate S t st u) ∧
      directStreamAttempt S t st (u ++ tail) = .done (evalCandidate S t st u) tail := by
  have hn : t.n = 512 ∨ t.n = 1024 := by
    rw [Math.CandidateDist.tn_eq hs]
    exact hs.key.deg
  refine ⟨?_, directStreamAttempt_eval S t hn st u tail hu⟩
  rw [readCandidate, readPath_eq hs _ _ _ _ _ hg hu hr, bind_ok]
  rfl

/-- External randomness and the reader model are separate fields. The
suffix and initial arrays may be correlated arbitrarily with the tape. -/
structure Source (Ω : Type) (t : Storage.ExpandedKey) where
  law : PMF Ω
  group : Ω → signing.LeafGroup
  reader : Ω → shake.Shake256Reader
  tape : Ω → List ℕ
  tail : Ω → List ℕ
  logn : ∀ ω ∈ law.support, (group ω).logn.val = t.logn
  delivers : ∀ ω ∈ law.support, streamDelivers (reader ω) (tape ω ++ tail ω)
  uniform : law.map tape = streamDist (directStreamLen t.n)

theorem Source.length {Ω : Type} (src : Source Ω t) (ω : Ω) (hω : ω ∈ src.law.support) :
    (src.tape ω).length = directStreamLen t.n := by
  refine (Math.StreamWalk.streamDist_support_length _ _ ?_).1
  rw [← src.uniform, PMF.support_map]
  exact ⟨ω, hω, rfl⟩

theorem readPath_dist {Ω : Type} (hs : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (tg : Target) (src : Source Ω t) :
    src.law.map (fun ω => readPath hs tg (src.group ω) (src.reader ω)) =
      (distQd S t tg).map Result.ok := by
  rw [← candPath_dist hs tg, ← src.uniform, PMF.map_comp, PMF.map_comp]
  apply map_eq_on_support
  intro ω hω
  exact readPath_eq hs tg _ _ _ _ (src.logn ω hω) (src.length ω hω) (src.delivers ω hω)

theorem readCandidate_dist {Ω : Type} (hs : Math.SignerSetup xof tabs Pw S compact raw f g F G h t)
    (st : SignTarget) (src : Source Ω t) :
    src.law.map (fun ω => readCandidate hs st (src.group ω) (src.reader ω)) =
      (attQd S t st).map Result.ok := by
  rw [← evalCandidate_dist hs st, ← src.uniform, PMF.map_comp, PMF.map_comp]
  apply map_eq_on_support
  intro ω hω
  exact (readCandidate_eq hs st _ _ _ _ (src.logn ω hω) (src.length ω hω)
    (src.delivers ω hω)).1

end FalconQ64.Refine.IndependentPath
