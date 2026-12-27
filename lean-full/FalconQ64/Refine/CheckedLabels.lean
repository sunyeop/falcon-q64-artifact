/-
Realizing a deterministic signing call by finite labeled tapes.
A reader exists for every actual tape by the external SHAKE delivery
hypothesis. This construction makes no distributional claim about SHAKE.
-/
import FalconQ64.Refine.CheckedRows

set_option autoImplicit false

namespace FalconQ64.Refine.CheckedOutput

open Aeneas Aeneas.Std Result falcon_scalar
open FalconQ64.Spec
open FalconQ64.Spec.DirectSigner (XofStreams ClearOk ShakeRefines prepXof saltLen
  attemptStreamPrefix streamDelivers)
open FalconQ64.Spec.WalkSampler (directStreamLen)
open FalconQ64.Math.CheckedCalls
open FalconQ64.Math.FullQueryProcess (Stop)
open RustForgery (PreparedKey)
open RustQueries (Reply)

variable {n : ℕ}

/-- Ask the extracted stream generator for an empty salt. This yields a
reader at the beginning of the output, with the exact encoded u64 label
and all bytes still available, including the salt. -/
theorem reader_for_label (key : PreparedKey n) (X : List ℕ → ℕ → ℕ) (hX : XofStreams X)
    (a : Request) (k L : ℕ) (hk : k < 2 ^ 64) :
    ∃ r, streamDelivers r (attemptStreamPrefix X (a.input key.mathKey.t) k L) := by
  let ctr : Std.U64 := ⟨BitVec.ofNat 64 k⟩
  have hctr : ctr.val = k := by
    change (BitVec.ofNat 64 k).toNat = k
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  have hm := (FullRust.hashRequest_spec X hX _ _ key.view a.raw SignEntry.domain).2
  obtain ⟨he, _, hhe⟩ := hedge_spec key X hX a _ hm
  let salt := (Array.repeat 0#usize 0#u8).to_slice
  obtain ⟨⟨reader, _⟩, _, _, _, hs⟩ := exists_ok_of_spec
    (DirectOutput.pseudorandom_stream_spec X hX he ctr salt)
  rw [hhe, hctr, show salt.length = 0 by rfl] at hs
  have hzero (f : ℕ → ℕ) : SignLoop.dropStream f 0 = f := by
    funext j
    simp [SignLoop.dropStream]
  rw [hzero] at hs
  exact ⟨reader, Spec.DirectSigner.streams_streamDelivers hs L⟩

/-- Select a single delivery function for all labels and all valid public
requests. No property is required on lists that are never produced. -/
theorem reader_for_all_labels (key : PreparedKey n) (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) :
    ∃ read : List ℕ → shake.Shake256Reader, ∀ (a : Request) (k L : ℕ), k < 2 ^ 64 →
      let z := attemptStreamPrefix X (a.input key.mathKey.t) k L
      streamDelivers (read z) z := by
  classical
  obtain ⟨fallback, _⟩ := hX (Array.make 0#usize ([] : List (Slice Std.U8))).to_slice
  let read := fun z => if h : ∃ r, streamDelivers r z then h.choose else fallback
  refine ⟨read, ?_⟩
  intro a k L hk
  have h := reader_for_label key X hX a k L hk
  dsimp only [read]
  rw [dite_eq_left h]
  exact h.choose_spec

/-- All u64 labels of a single request, represented without evaluating
the list during the proof. -/
def labelRow (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey) (a : Request) (L : ℕ) :
    List (List ℕ) :=
  (List.range (2 ^ 64)).map fun k => attemptStreamPrefix X (a.input t) k L

theorem labelRow_get (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey) (a : Request)
    (L k : ℕ) (hk : k < 2 ^ 64) :
    (labelRow X t a L)[k]? = some (attemptStreamPrefix X (a.input t) k L) := by
  have hl : k < (labelRow X t a L).length := by
    simpa only [labelRow, List.length_map, List.length_range] using hk
  rw [List.getElem?_eq_getElem hl]
  simp only [labelRow, List.getElem_map, List.getElem_range]

/-- Finite tapes generated from the actual deterministic signing inputs.
Rows following a stop are immaterial. -/
noncomputable def labelRows (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey)
    (adv : List Reply → Request) (L : ℕ) : ℕ → List Reply → List (List (List ℕ))
  | 0, _ => []
  | q + 1, obs => labelRow X t (adv obs) L ::
      labelRows X t adv L q (obs ++ [expectedReplies X t adv L obs])

theorem labelRows_length (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey)
    (adv : List Reply → Request) (L q : ℕ) (obs : List Reply) :
    (labelRows X t adv L q obs).length = q := by
  induction q generalizing obs with
  | zero => rfl
  | succ q ih => simp only [labelRows, List.length_cons, ih]

/-- Only requests actually made require hash termination and regular
reconstruction on their reached attempts. -/
def SafeQueries (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey)
    (adv : List Reply → Request) (L : ℕ) (stop : Stop) : ℕ → List Reply → Prop
  | 0, _ => True
  | q + 1, obs => stop obs = false →
      Reached X t ((adv obs).input t) L ∧
      SafeQueries X t adv L stop q (obs ++ [expectedReplies X t adv L obs])

theorem aligned_rows (X : List ℕ → ℕ → ℕ) (t : Storage.ExpandedKey)
    (adv : List Reply → Request) (L : ℕ) (stop : Stop)
    (read : List ℕ → shake.Shake256Reader)
    (hread : ∀ (a : Request) (k : ℕ), k < 2 ^ 64 →
      let z := attemptStreamPrefix X (a.input t) k L
      streamDelivers (read z) z)
    (q : ℕ) (obs : List Reply) (hs : SafeQueries X t adv L stop q obs) :
    GoodRows (fun pre => Aligned X t (adv pre) L read)
      (expectedReplies X t adv L) stop obs (labelRows X t adv L q obs) := by
  induction q generalizing obs with
  | zero => trivial
  | succ q ih =>
    intro hstop
    obtain ⟨ha, ht⟩ := hs hstop
    refine ⟨⟨ha, ?_⟩, ih _ ht⟩
    intro k hk
    have hmax := (firstStop_spec (outcomes X t ((adv obs).input t) L)).1
    have hlt : k < 2 ^ 64 := lt_of_le_of_lt hk (Nat.lt_of_succ_le hmax)
    exact ⟨labelRow_get _ _ _ _ _ hlt, hread _ _ hlt⟩

/-- For every valid registered key and public sequence of signing requests,
the deterministic Rust entry point and the tape interpreter agree when
using the actual labeled tapes. The reader is constructed, and no matching
or uniformity premise on deterministic SHAKE outputs is used. -/
theorem executeQueries_labeled (X : List ℕ → ℕ → ℕ)
    (hX : XofStreams X) (hc : ClearOk) (hP : ShakeRefines (prepXof X))
    (input : FullRust.KeyInput n X) :
    let key := FullRust.install hP input
    ∃ read : List ℕ → shake.Shake256Reader,
    ∀ (adv : List Reply → Request) (L : ℕ) (stop : Stop) (s : FullRust.State n) (q : ℕ),
      saltLen + directStreamLen key.mathKey.t.n ≤ L →
      SafeQueries X key.mathKey.t adv L stop q [] →
      publicCalls (fun pre => execute input.raw (adv pre)) stop q [] =
        some (tapeCalls key adv read stop [] s (labelRows X key.mathKey.t adv L q [])) := by
  intro key
  obtain ⟨read, hr⟩ := reader_for_all_labels key X hX
  refine ⟨read, ?_⟩
  intro adv L stop s q hl hs
  have h := executeQueries_public X hX hc hP input adv L read stop s
    (labelRows X key.mathKey.t adv L q []) hl
    (aligned_rows X key.mathKey.t adv L stop read (fun a k => hr a k L) q [] hs)
  rw [labelRows_length] at h
  exact h

end FalconQ64.Refine.CheckedOutput
