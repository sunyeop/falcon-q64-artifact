/-
The finite label lists of a deterministic public run lie in the support
of the fresh-tape experiment. Thus a reader for that experiment can also
be used to realize every safe public run. Support membership alone gives
no comparison of probabilities.
-/
import FalconQ64.Refine.CheckedLaw

set_option autoImplicit false

namespace FalconQ64.Refine.CheckedOutput

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec FalconQ64.Spec.PathDist
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk ShakeRefines prepXof
  attemptStreamPrefix streamDelivers streamDelivers_read)
open FalconQ64.Math.CheckedCalls
open FalconQ64.Math.FullQueryProcess (Stop lastCounter queryTapes stoppedWithState
  executeQueries_dist)
open RustForgery (PreparedKey)
open RustQueries (Reply)

variable {n : ℕ}

/-- The delivery contract itself enforces the byte bound, including at
intermediate read positions. No numerical assumption about X is required. -/
theorem delivered_bytes (r : shake.Shake256Reader) (z : List ℕ)
    (hz : streamDelivers r z) : ∀ b ∈ z, b < 256 := by
  induction z generalizing r with
  | nil => simp
  | cons x xs ih =>
    let buf := (Array.repeat 1#usize 0#u8).to_slice
    have hl : buf.length = 1 := by rfl
    obtain ⟨r', out, _, _, hv, hs⟩ :=
      streamDelivers_read hz buf (by rw [hl, List.length_cons]; omega)
    rw [hl] at hv hs
    have hx : x ∈ Spec.DirectSigner.bytesOf out.val := by rw [hv]; simp
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact StorageAux.bytesOf_lt _ _ hx
    · exact ih r' hs b hb

theorem label_supported (key : PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (a : Request) (k : ℕ) (hk : k < 2 ^ 64) :
    attemptStreamPrefix X (a.input key.mathKey.t) k (need key.mathKey.t) ∈
      (FullRust.tapes key 0).support := by
  obtain ⟨r, hr⟩ := reader_for_label key X hX a k (need key.mathKey.t) hk
  rw [FullRust.tapes, Nat.add_zero, PMF.mem_support_iff, Math.streamDist_apply,
    ite_eq_left ⟨SignLoop.prefixBytes_length _ _, delivered_bytes r _ hr⟩]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (by norm_num))

private theorem product_supported {α : Type} (μ : PMF α) (m : ℕ) (xs : List α)
    (hl : xs.length = m) (hs : ∀ x ∈ xs, x ∈ μ.support) (pre : List α) :
    xs ∈ (seqDist (fun _ => μ) m pre).support := by
  subst m
  induction xs generalizing pre with
  | nil => simp [seqDist]
  | cons x xs ih =>
    rw [List.length_cons, seqDist, PMF.support_bind]
    refine Set.mem_iUnion₂.mpr ⟨x, hs x List.mem_cons_self, ?_⟩
    rw [PMF.support_map]
    exact ⟨xs, ih (fun y h => hs y (List.mem_cons_of_mem _ h)) _, rfl⟩

theorem labelRow_supported (key : PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (a : Request) :
    labelRow X key.mathKey.t a (need key.mathKey.t) ∈
      (seqDist (fun _ => FullRust.tapes key 0) (lastCounter+1) []).support := by
  refine product_supported _ _ _ ?_ ?_ _
  · rw [labelRow, List.length_map, List.length_range]
    norm_num [lastCounter]
  · intro z hz
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hz
    exact label_supported key X hX a k (List.mem_range.mp hk)

theorem labelRows_supported (key : PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (adv : List Reply → Request) (q : ℕ) (obs : List Reply) :
    labelRows X key.mathKey.t adv (need key.mathKey.t) q obs ∈
      (queryTapes (FullRust.tapes key 0) q).support := by
  unfold queryTapes
  refine product_supported _ _ _ (labelRows_length _ _ _ _ _ _) ?_ _
  induction q generalizing obs with
  | zero => simp [labelRows]
  | succ q ih =>
    intro row hrow
    rw [labelRows] at hrow
    rcases List.mem_cons.mp hrow with he | h
    · rw [he]
      exact labelRow_supported key X hX (adv obs)
    · exact ih _ row h

/-- The particular finite tape evaluation on a labeled row array is a
possible outcome of the fresh adaptive oracle with the identical reader,
initial state, query limit and stopping rule. -/
theorem labeled_in_support (key : PreparedKey n) (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) (adv : List Reply → Request) (read : List ℕ → shake.Shake256Reader)
    (stop : Stop) (s : FullRust.State n) (q : ℕ) (obs : List Reply) :
    tapeCalls key adv read stop obs s
        (labelRows X key.mathKey.t adv (need key.mathKey.t) q obs) ∈
      (stoppedWithState (fun pre _ => FullRust.trial key (adv pre).raw read)
        stop q obs s).support := by
  let f := tapeCalls key adv read stop obs s
  have h : f (labelRows X key.mathKey.t adv (need key.mathKey.t) q obs) ∈
      ((queryTapes (FullRust.tapes key 0) q).map f).support := by
    rw [PMF.support_map]
    exact ⟨_, labelRows_supported key X hX adv q obs, rfl⟩
  unfold f tapeCalls queryTapes at h
  rw [executeQueries_dist] at h
  exact h

/-- Apply the actual-public-function result with the same reader supplied
to the statistical experiment. This removes any need for a separate reader
hypothesis on deterministic label streams. -/
theorem supported_public (key : PreparedKey n) (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) (hc : ClearOk)
    (raw : Slice Std.U8) (v : alloc.vec.Vec Std.U8)
    (hv : preparation.prepare_key_q64 raw = ok (some v))
    (hk : signing.SigningKey.from_prepared v.slice = ok (some key.runtimeKey))
    (adv : List Reply → Request) (read : List ℕ → shake.Shake256Reader)
    (hr : FullRust.Delivers key 0 read) (stop : Stop) (s : FullRust.State n) (q : ℕ)
    (hs : SafeQueries X key.mathKey.t adv (need key.mathKey.t) stop q []) :
    ∃ ys, publicCalls (fun pre => execute raw (adv pre)) stop q [] = some ys ∧
      ys ∈ (stoppedWithState (fun pre _ => FullRust.trial key (adv pre).raw read)
        stop q [] s).support := by
  have ha := aligned_rows X key.mathKey.t adv (need key.mathKey.t) stop read
    (fun a k h => hr _ (label_supported key X hX a k h)) q [] hs
  have he := executeQueries_of_installed key X hX hc raw v hv hk adv _ le_rfl
    read stop [] s _ ha
  rw [labelRows_length] at he
  exact ⟨_, he, labeled_in_support key X hX adv read stop s q []⟩

/-- Every safe deterministic public run is in the support of the fresh
experiment on that valid key. The two probability laws can differ. -/
theorem supported_registered (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) (hc : ClearOk) (hP : ShakeRefines (prepXof X))
    (input : FullRust.KeyInput n X) (adv : List Reply → Request)
    (read : List ℕ → shake.Shake256Reader) (stop : Stop) (s : FullRust.State n) (q : ℕ) :
    let key := FullRust.install hP input
    FullRust.Delivers key 0 read →
    SafeQueries X key.mathKey.t adv (need key.mathKey.t) stop q [] →
    ∃ ys, publicCalls (fun pre => execute input.raw (adv pre)) stop q [] = some ys ∧
      ys ∈ (stoppedWithState (fun pre _ => FullRust.trial key (adv pre).raw read)
        stop q [] s).support := by
  intro key hr hs
  obtain ⟨v, hv, _, hk⟩ := FullRust.key_entry hP input
  exact supported_public key X hX hc input.raw v hv hk adv read hr stop s q hs

end FalconQ64.Refine.CheckedOutput
