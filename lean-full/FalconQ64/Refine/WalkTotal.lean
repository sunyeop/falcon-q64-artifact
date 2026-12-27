/-
A complete run of the translated sampler. A reader delivering enough bytes
suffices for the two recursive walks to return. No successful virtual drive,
history regularity or a priori bound on any sampled integer is required.

A normal Rust range failure is observable as `some (none, coordinates)`.
The outer `none` denotes a non-returning or erroneous Aeneas evaluation.
The uniform-input law below excludes that case on the whole support.
-/
import FalconQ64.Refine.DirectWalkInst
import FalconQ64.Refine.WalkCandidate

set_option autoImplicit false

namespace FalconQ64.Refine.WalkTotal

open Aeneas Aeneas.Std Result
open falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.Walk FalconQ64.Spec.WalkSampler
open FalconQ64.Spec.DirectSigner (KeyView resOf streamDelivers directCodeTables)
open FalconQ64.Spec.SignAttempt (SignTarget rangeFails)
open FalconQ64.Spec.KeyDomain (Poly)
open FalconQ64.Refine.WalkCandidate

/-- The protocol byte budget uses the block dimensions in the extracted
code. Each candidate has two trees of `n` coordinates. -/
theorem directStreamLen_code (n : ℕ) :
    directStreamLen n = direct_group.BLOCK_BYTES.val *
      (2 * n / direct_group.BLOCK_DRAWS.val) := by
  have hp : direct_group.BLOCK_DRAWS.val = positions := by
    simp [direct_group.BLOCK_DRAWS, positions]
  have hb : direct_group.BLOCK_BYTES.val = blockBytes := by
    simp [direct_group.BLOCK_BYTES, blockBytes]
  rw [hp, hb]
  rfl

/-- The initial slices contain centered residues. The scratch space contains
two tree buffers. All of these preconditions refer to the call inputs. -/
structure Input (t : Storage.ExpandedKey) where
  key : signing.SigningKey
  z0 : Slice Std.I16
  z1 : Slice Std.I16
  buffers : Slice signing.fixed.TreeWord
  keyView : KeyView key t
  length0 : z0.length = t.n
  length1 : z1.length = t.n
  centered : ∀ j, |resOf z0 j| ≤ 6144 ∧ |resOf z1 j| ≤ 6144
  scratch : buffers.length = 2 * t.n

variable {t : Storage.ExpandedKey}

def Input.target (I : Input t) : Target := ⟨resOf I.z0, resOf I.z1⟩

/-- Only the initial center vectors enter the sampler. The salt and challenge
are read by other parts of the signer. -/
private def toSignTarget (I : Input t) : SignTarget :=
  ⟨[], [], I.z1.val.map (·.val), I.z0.val.map (·.val)⟩

private theorem toSignTarget_tg (I : Input t) : (toSignTarget I).tg = I.target := by
  have h (z : Slice Std.I16) (j : ℕ) : (z.val.map (·.val)).getD j 0 = resOf z j := by
    simp only [resOf, List.getD, List.getElem?_map]
    cases z.val[j]? <;> rfl
  unfold toSignTarget SignTarget.tg Input.target
  exact congrArg₂ Target.mk (funext (h I.z0)) (funext (h I.z1))

/-- Read the output slices in traversal order, including the writes made on
an integer-part failure. -/
def coordinates (n : ℕ) (z0 z1 : Slice Std.I16) : List ℤ :=
  List.ofFn fun i : Fin (2 * n) =>
    if i.val < n then (z1.val.getD (stepCoord n i.val - n) 0#i16).val
    else (z0.val.getD (stepCoord n i.val) 0#i16).val

/-- Output computed from a virtual path. The range bit applies to the
integer part of the center, and `machineZ` describes the resulting write. -/
def writes (et : Storage.ExpandedKey) (out : WalkOut ℤ) (zs : List ℤ) :
    Option Unit × List ℤ :=
  (if rangeFails (out.visits et.n) then none else some (),
    List.ofFn fun i : Fin (2 * et.n) =>
      machineZ ((out.centers et.n).getD i.val 0) (zs.getD i.val 0))

/-- Apply the same output map to the virtual traversal on this history. -/
def pathView (et : Storage.ExpandedKey) (tg : Target) (zs : List ℤ) :
    Option Unit × List ℤ :=
  writes et (walk (fxArith directCodeTables et) et.n tg (fun i => zs.getD i 0)) zs

/-- The observer reads the return value and coordinates of the extracted
function itself. The extra outer option makes an Aeneas error visible. -/
noncomputable def observe (I : Input t) (reader : shake.Shake256Reader) :
    Option (Option Unit × List ℤ) := by
  classical
  exact if h : ∃ result, signing.sample_pair I.key I.z0 I.z1 I.buffers reader = ok result then
    some (h.choose.1, coordinates t.n h.choose.2.1 h.choose.2.2.1)
  else none

private theorem observe_ok (I : Input t) (reader : shake.Shake256Reader)
    {r : Option Unit} {z0' z1' : Slice Std.I16} {buf' : Slice signing.fixed.TreeWord}
    {reader' : shake.Shake256Reader}
    (he : signing.sample_pair I.key I.z0 I.z1 I.buffers reader = ok (r, z0', z1', buf', reader')) :
    observe I reader = some (r, coordinates t.n z0' z1') := by
  have hrun : ∃ result, signing.sample_pair I.key I.z0 I.z1 I.buffers reader = ok result :=
    ⟨_, he⟩
  unfold observe
  rw [dite_eq_left hrun, Result.ok_injective (hrun.choose_spec.symm.trans he)]

/-- A tape prefix of the specified length always drives the virtual oracle.
The salt and challenge do not affect the traversal once both center vectors
have been supplied. -/
theorem input_path_exists (I : Input t) (hn : t.n = 512 ∨ t.n = 1024)
    (u rest : List ℕ) (hu : u.length = directStreamLen t.n) :
    ∃ out s, drive (fxArith directCodeTables t) t.n I.target
      (directDraw (Storage.degreeOf t.logn) t.leaves) (directStart (u ++ rest)) =
      .ok out (candPath directCodeTables t I.target u) s ∧ s.stream = rest := by
  simpa only [toSignTarget_tg] using
    directStreamAttempt_path directCodeTables t hn (toSignTarget I) u rest hu

variable {xof : Expand.Xof} {tabs : Expand.Tables} {P : ℕ → ℤ} {compact : Bool}
  {n : ℕ} {raw : List ℕ} {f g F G : Poly n} {h : Fin n → ℕ}

/-- Termination and functional correctness with an arbitrary unread suffix.
The byte budget is 376 bytes per 128 coordinates for the shared profile
and 640 bytes per 64 coordinates for the independent profile. -/
theorem sample_pair_total
    (hS : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (I : Input t) (reader : shake.Shake256Reader) (u rest : List ℕ)
    (hu : u.length = directStreamLen t.n) (hr : streamDelivers reader (u ++ rest)) :
    ∃ r z0' z1' buf' reader',
      signing.sample_pair I.key I.z0 I.z1 I.buffers reader = ok (r, z0', z1', buf', reader') ∧
      streamDelivers reader' rest ∧ buf'.length = I.buffers.length ∧
      z0'.length = I.z0.length ∧ z1'.length = I.z1.length ∧
      (r, coordinates t.n z0' z1') = pathView t I.target (candPath directCodeTables t I.target u) := by
  have hn : t.n = 512 ∨ t.n = 1024 := by rw [Math.CandidateDist.tn_eq hS]; exact hS.key.deg
  obtain ⟨out, s, hd, hs⟩ := input_path_exists I hn u rest hu
  obtain ⟨z0', z1', buf', reader', hrust, hread, hbuf, h0, h1, hz⟩ :=
    DirectWalkInst.direct_walk_refines_supported_holds I.key t I.keyView hS I.z0 I.z1
      I.length0 I.length1 I.centered I.buffers I.scratch reader (u ++ rest) hr out _ s hd
  rw [hs] at hread
  have hag := DirectWalk.direct_drive_levels hS I.target I.centered (u ++ rest) out _ s hd
  have he := hag.recurrence
  unfold Math.FullExpansion.Factor.fixedWalk at he
  refine ⟨_, z0', z1', buf', reader', hrust, hread, hbuf, h0, h1, ?_⟩
  dsimp only [pathView, writes, coordinates]
  rw [he]
  exact congrArg (Prod.mk _) (congrArg List.ofFn (funext fun i => hz i.val i.isLt))

/-- Appendix D.7 for the translated entry point. The observed outputs,
the sampler path and the bounds at all levels use one traversal with
the same unread suffix. The result covers both values of the range bit. -/
theorem sample_pair_levels
    (hS : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (I : Input t) (reader : shake.Shake256Reader) (u rest : List ℕ)
    (hu : u.length = directStreamLen t.n) (hr : streamDelivers reader (u ++ rest)) :
    let zs := candPath directCodeTables t I.target u
    ∃ out s r z0' z1' buf' reader',
      Math.FullExpansion.Level.Agreement directCodeTables t t.n I.target
        (directDraw (Storage.degreeOf t.logn) t.leaves) (directStart (u ++ rest)) s out zs ∧
      s.stream = rest ∧
      signing.sample_pair I.key I.z0 I.z1 I.buffers reader = ok (r, z0', z1', buf', reader') ∧
      streamDelivers reader' rest ∧ buf'.length = I.buffers.length ∧
      z0'.length = I.z0.length ∧ z1'.length = I.z1.length ∧
      (r, coordinates t.n z0' z1') = writes t out zs := by
  have hn : t.n = 512 ∨ t.n = 1024 := by rw [Math.CandidateDist.tn_eq hS]; exact hS.key.deg
  obtain ⟨out, s, hd, hs⟩ := input_path_exists I hn u rest hu
  have hag := DirectWalk.direct_drive_levels hS I.target I.centered (u ++ rest) out _ s hd
  obtain ⟨r, z0', z1', buf', reader', hrust, hread, hbuf, h0, h1, hw⟩ :=
    sample_pair_total hS I reader u rest hu hr
  have he := hag.recurrence
  unfold Math.FullExpansion.Factor.fixedWalk at he
  rw [pathView, he] at hw
  exact ⟨out, s, r, z0', z1', buf', reader', hag, hs, hrust, hread, hbuf, h0, h1, hw⟩

/-- A suffix may depend on the prefix. It does not affect the observed
result, and `sample_pair_total` shows that it remains available for reading. -/
theorem observe_eq_append
    (hS : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (I : Input t) (reader : shake.Shake256Reader) (u rest : List ℕ)
    (hu : u.length = directStreamLen t.n) (hr : streamDelivers reader (u ++ rest)) :
    observe I reader = some (pathView t I.target (candPath directCodeTables t I.target u)) := by
  obtain ⟨r, z0', z1', buf', reader', he, _, _, _, _, hv⟩ :=
    sample_pair_total hS I reader u rest hu hr
  rw [observe_ok I reader he, hv]

/-- The exact observation agrees on every input tape of the prescribed size. -/
theorem observe_eq
    (hS : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (I : Input t) (reader : shake.Shake256Reader) (u : List ℕ)
    (hu : u.length = directStreamLen t.n) (hr : streamDelivers reader u) :
    observe I reader = some (pathView t I.target (candPath directCodeTables t I.target u)) :=
  observe_eq_append hS I reader u [] hu (by simpa using hr)

/-- Only the used bytes must have the uniform law. The SHAKE reader may
retain arbitrary extra state correlated with the bytes. Each delivered
prefix determines the observation, including on range failure. -/
theorem sample_pair_law_of_tapes {Ω : Type}
    (hS : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (I : Input t) (μ : PMF Ω) (reader : Ω → shake.Shake256Reader)
    (u rest : Ω → List ℕ) (hu : μ.map u = streamDist (directStreamLen t.n))
    (hr : ∀ ω ∈ μ.support, streamDelivers (reader ω) (u ω ++ rest ω)) :
    μ.map (fun ω => observe I (reader ω)) =
      (distQd directCodeTables t I.target).map (fun zs => some (pathView t I.target zs)) := by
  rw [← candPath_dist hS I.target, ← hu, PMF.map_comp, PMF.map_comp]
  unfold PMF.map
  apply Math.DirectTransfer.bind_congr_support
  intro ω hω
  have hmem : u ω ∈ (streamDist (directStreamLen t.n)).support := by
    rw [← hu, PMF.support_map]
    exact ⟨ω, hω, rfl⟩
  exact congrArg PMF.pure (observe_eq_append hS I (reader ω) (u ω) (rest ω)
    (Math.StreamWalk.streamDist_support_length _ _ hmem).1 (hr ω hω))

/-- Exact push-forward law of the translated return bit and both output
buffers in traversal order. Every draw is included, even on range failure. -/
theorem sample_pair_law
    (hS : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (I : Input t) (reader : List ℕ → shake.Shake256Reader)
    (hr : ∀ u ∈ (streamDist (directStreamLen t.n)).support, streamDelivers (reader u) u) :
    (streamDist (directStreamLen t.n)).map (fun u => observe I (reader u)) =
      (distQd directCodeTables t I.target).map (fun zs => some (pathView t I.target zs)) :=
  sample_pair_law_of_tapes hS I _ reader id (fun _ => []) (PMF.map_id _)
    (fun u hu => by simpa using hr u hu)

/-- Treat a missing Aeneas result conservatively as a failure. -/
def failed : Option (Option Unit × List ℤ) → Bool
  | some (r, _) => r.isNone
  | none => true

/-- An absent evaluation and an ordinary range failure are both outside
the event that the actual translated function returns `Some(())`. -/
theorem failed_iff (I : Input t) (reader : shake.Shake256Reader) :
    failed (observe I reader) = true ↔
    ¬ ∃ z0' z1' buffers' reader', signing.sample_pair I.key I.z0 I.z1 I.buffers reader =
      ok (some (), z0', z1', buffers', reader') := by
  constructor
  · intro hf
    rintro ⟨z0', z1', buf', reader', he⟩
    rw [observe_ok I reader he] at hf
    exact Bool.false_ne_true hf
  · intro h
    by_cases hrun : ∃ result, signing.sample_pair I.key I.z0 I.z1 I.buffers reader = ok result
    · obtain ⟨⟨r, z0', z1', buf', reader'⟩, he⟩ := hrun
      rw [observe_ok I reader he]
      cases r with
      | none => rfl
      | some x =>
        cases x
        exact False.elim (h ⟨_, _, _, _, he⟩)
    · unfold observe
      rw [dite_eq_right hrun]
      rfl

/-- The flag of the projected candidate is exactly the range test. -/
theorem failed_path (I : Input t) (Q : PMF (List ℤ)) :
    (Q.map (fun zs => some (pathView t I.target zs))).map failed =
      Q.map (fun zs => rangeFails ((walk (fxArith directCodeTables t) t.n I.target
        (fun i => zs.getD i 0)).visits t.n)) := by
  rw [PMF.map_comp]
  congr 1
  funext zs
  simp only [Function.comp_apply, failed, pathView, writes]
  cases rangeFails ((walk (fxArith directCodeTables t) t.n I.target
    (fun i => zs.getD i 0)).visits t.n) <;> rfl

/-- The translated failure bit has precisely the distribution of the range
test on the virtual candidate path. -/
theorem range_failure_law
    (hS : Math.SignerSetup xof tabs P directCodeTables compact raw f g F G h t)
    (I : Input t) (reader : List ℕ → shake.Shake256Reader)
    (hr : ∀ u ∈ (streamDist (directStreamLen t.n)).support, streamDelivers (reader u) u) :
    ((streamDist (directStreamLen t.n)).map (fun u => observe I (reader u))).map failed =
      (distQd directCodeTables t I.target).map (fun zs =>
        rangeFails ((walk (fxArith directCodeTables t) t.n I.target
          (fun i => zs.getD i 0)).visits t.n)) := by
  rw [sample_pair_law hS I reader hr, failed_path]

end FalconQ64.Refine.WalkTotal
